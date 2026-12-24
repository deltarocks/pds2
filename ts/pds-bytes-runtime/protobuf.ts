import { errors, Input, type Native, Output, utf8_decode, utf8_len } from "./mod.ts";

export const VARINT = 0;
export const I64 = 1;
export const LEN = 2;
export const I32 = 5;

export function readVarint32(input: Input): number {
	let b = input.read();
	if (b < 0x80) {
		return b;
	}
	let out = b & 0x7f;
	b = input.read();
	out |= (b & 0x7f) << 7;
	if (b < 0x80) {
		return out >>> 0;
	}
	b = input.read();
	out |= (b & 0x7f) << 14;
	if (b < 0x80) {
		return out >>> 0;
	}
	b = input.read();
	out |= (b & 0x7f) << 21;
	if (b < 0x80) {
		return out >>> 0;
	}
	b = input.read();
	out |= (b & 0x0f) << 28;
	if (b < 0x80) {
		return out >>> 0;
	}
	for (let i = 5; i < 10; i++) {
		if (input.read() < 0x80) {
			return out >>> 0;
		}
	}
	throw new errors.VarintTooLong.Error();
}

export function writeVarint32(output: Output, value: number): void {
	let v = value >>> 0;
	while (v >= 0x80) {
		output.write_byte((v & 0x7f) | 0x80);
		v >>>= 7;
	}
	output.write_byte(v);
}

export function varint32Size(value: number): number {
	const v = value >>> 0;
	if (v < (1 << 7)) {
		return 1;
	}
	if (v < (1 << 14)) {
		return 2;
	}
	if (v < (1 << 21)) {
		return 3;
	}
	if (v < (1 << 28)) {
		return 4;
	}
	return 5;
}

export function readVarint(input: Input): bigint {
	const first = input.read();
	if ((first & 0x80) === 0) {
		return BigInt(first);
	}
	let out = BigInt(first & 0x7f);
	for (let i = 1; i < 10; i++) {
		const b = input.read();
		out |= BigInt(b & 0x7f) << BigInt(7 * i);
		if ((b & 0x80) === 0) {
			return BigInt.asUintN(64, out);
		}
	}
	throw new errors.VarintTooLong.Error();
}

export function writeVarint(output: Output, value: bigint): void {
	if (value >= 0n && value < 0x80n) {
		output.write_byte(Number(value));
		return;
	}
	let v = BigInt.asUintN(64, value);
	while (v >= 0x80n) {
		output.write_byte(Number(v & 0x7fn) | 0x80);
		v >>= 7n;
	}
	output.write_byte(Number(v));
}

export function varintSize(value: bigint): number {
	if (value >= 0n && value < 0x80n) {
		return 1;
	}
	let v = BigInt.asUintN(64, value);
	let n = 1;
	while (v >= 0x80n) {
		v >>= 7n;
		n++;
	}
	return n;
}

export function readKey(input: Input): [number, number] {
	const key = readVarint32(input);
	if (key >>> 3 === 0) {
		throw new errors.InvalidFieldNumber.Error();
	}
	return [key >>> 3, key & 7];
}

export function writeKey(output: Output, number: number, wire: number): void {
	writeVarint32(output, ((number << 3) | (wire & 7)) >>> 0);
}

export function keySize(number: number): number {
	return varint32Size((number << 3) >>> 0);
}

export function expect(wire: number, expected: number): void {
	if (wire !== expected) {
		throw new errors.WireTypeMismatch.Error();
	}
}

export function len<I extends Input>(input: I): I {
	return input.take(readVarint32(input));
}

/** Which required fields a message which was read must have. */
export type Check = "all" | "nested" | "none";

export function within(check: Check, merged: boolean): Check {
	if (check === "none") {
		return check;
	}
	return merged ? "nested" : "all";
}

export function writeLen(output: Output, n: number): void {
	writeVarint32(output, n);
}

export function lenSize(n: number): number {
	return varint32Size(n) + n;
}

export function skip(input: Input, wire: number): void {
	switch (wire) {
		case VARINT:
			readVarint(input);
			return;
		case I64:
			input.take(8);
			return;
		case LEN:
			len(input);
			return;
		case I32:
			input.take(4);
			return;
		default:
			throw new errors.InvalidWireType.Error();
	}
}

function varint<T>(decode: (v: bigint) => T, encode: (v: T) => bigint): Native<T> {
	return {
		serialize(v: T, output: Output): void {
			writeVarint(output, encode(v));
		},
		deserialize(input: Input): T {
			return decode(readVarint(input));
		},
		size_of(v: T): number {
			return varintSize(encode(v));
		},
	};
}

export const pds_int32: Native<number> = {
	serialize(v: number, output: Output): void {
		if (v >= 0) {
			writeVarint32(output, v);
		} else {
			writeVarint(output, BigInt(v | 0));
		}
	},
	deserialize(input: Input): number {
		return readVarint32(input) | 0;
	},
	size_of(v: number): number {
		return v < 0 ? 10 : varint32Size(v);
	},
};
export const pds_int64 = varint<bigint>((v) => BigInt.asIntN(64, v), (v) => v);
export const pds_uint32: Native<number> = {
	serialize(v: number, output: Output): void {
		writeVarint32(output, v);
	},
	deserialize(input: Input): number {
		return readVarint32(input);
	},
	size_of(v: number): number {
		return varint32Size(v);
	},
};
export const pds_uint64 = varint<bigint>((v) => v, (v) => v);
export const pds_sint32: Native<number> = {
	serialize(v: number, output: Output): void {
		writeVarint32(output, ((v << 1) ^ (v >> 31)) >>> 0);
	},
	deserialize(input: Input): number {
		const n = readVarint32(input);
		return (n >>> 1) ^ -(n & 1);
	},
	size_of(v: number): number {
		return varint32Size(((v << 1) ^ (v >> 31)) >>> 0);
	},
};
export const pds_sint64 = varint<bigint>(
	(v) => (v >> 1n) ^ -(v & 1n),
	(v) => BigInt.asUintN(64, (v << 1n) ^ (v >> 63n)),
);
export const pds_bool: Native<boolean> = {
	serialize(v: boolean, output: Output): void {
		output.write_byte(v ? 1 : 0);
	},
	deserialize(input: Input): boolean {
		const first = input.peek();
		if (first < 0x80) {
			input.skip();
			return first !== 0;
		}
		return readVarint(input) !== 0n;
	},
	size_of(_v: boolean): number {
		return 1;
	},
};

const scratch = new Uint8Array(8);
const scratchView = new DataView(scratch.buffer);
const scratchSlices: Record<number, Uint8Array<ArrayBuffer>> = {
	4: scratch.subarray(0, 4),
	8: scratch,
};

function fixed<T>(
	size: number,
	get: (view: DataView, at: number) => T,
	set: (view: DataView, v: T) => void,
): Native<T> {
	const slice = scratchSlices[size];
	return {
		serialize(v: T, output: Output): void {
			set(scratchView, v);
			output.write(slice);
		},
		deserialize(input: Input): T {
			return input.fixed(size, get);
		},
		size_of(_v: T): number {
			return size;
		},
	};
}

export const pds_fixed32 = fixed<number>(4, (d, at) => d.getUint32(at, true), (d, v) => d.setUint32(0, v, true));
export const pds_fixed64 = fixed<bigint>(
	8,
	(d, at) => d.getBigUint64(at, true),
	(d, v) => d.setBigUint64(0, v, true),
);
export const pds_sfixed32 = fixed<number>(4, (d, at) => d.getInt32(at, true), (d, v) => d.setInt32(0, v, true));
export const pds_sfixed64 = fixed<bigint>(
	8,
	(d, at) => d.getBigInt64(at, true),
	(d, v) => d.setBigInt64(0, v, true),
);
export const pds_float = fixed<number>(4, (d, at) => d.getFloat32(at, true), (d, v) => d.setFloat32(0, v, true));
export const pds_double = fixed<number>(8, (d, at) => d.getFloat64(at, true), (d, v) => d.setFloat64(0, v, true));

export const pds_string: Native<string> = {
	serialize(v: string, output: Output): void {
		output.write_string(v);
	},
	deserialize(input: Input): string {
		return utf8_decode(input.read_rest());
	},
	size_of(v: string): number {
		return utf8_len(v);
	},
};

export const pds_bytes: Native<Uint8Array> = {
	serialize(v: Uint8Array, output: Output): void {
		output.write(v);
	},
	deserialize(input: Input): Uint8Array {
		return input.read_rest();
	},
	size_of(v: Uint8Array): number {
		return v.length;
	},
};
