import { errors, Input, type Native, Output, utf8_decode, utf8_len } from "./mod.ts";

export const VARINT = 0;
export const I64 = 1;
export const LEN = 2;
export const I32 = 5;

export function readVarint32(input: Input): number {
	return input.varint();
}

export function writeVarint32(output: Output, value: number): void {
	output.write_varint(value >>> 0);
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
	const low = input.varint();
	return join(low, input.high);
}

function join(low: number, high: number): bigint {
	return high === 0 ? BigInt(low) : BigInt(high) << 32n | BigInt(low);
}

export function writeVarint(output: Output, value: bigint): void {
	const n = Number(value);
	if (n >= 0 && n <= 0xffffffff) {
		output.write_varint(n);
		return;
	}
	output.write_varint(Number(BigInt.asUintN(32, value)), Number(BigInt.asUintN(32, value >> 32n)));
}

export function varintSize(value: bigint): number {
	const n = Number(value);
	if (n >= 0 && n <= 0xffffffff) {
		return varint32Size(n);
	}
	const high = Number(BigInt.asUintN(32, value >> 32n));
	return Math.ceil((64 - Math.clz32(high)) / 7);
}

export function readKey(input: Input): [number, number] {
	const key = readVarint32(input);
	if (key >>> 3 === 0 || input.high !== 0) {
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
	const n = readVarint32(input);
	if (input.high !== 0) {
		throw new errors.InvalidLength.Error();
	}
	return input.take(n);
}

/** Which required fields a message which was read must have. */
export type Check = "all" | "nested" | "none";

export function within(check: Check, merged: boolean): Check {
	if (check === "none") {
		return check;
	}
	return merged ? "nested" : "all";
}

/** Sizes of the messages nested in one, in the order in which they are written. */
export class Sizes {
	#list: number[] = [];
	#at = 0;
	#recorded: boolean;

	constructor(recorded = true) {
		this.#recorded = recorded;
	}

	nested<T>(value: T, measure: (value: T, sizes: Sizes) => number): number {
		if (!this.#recorded) {
			return measure(value, this);
		}
		const at = this.#list.push(0) - 1;
		return this.#list[at] = measure(value, this);
	}

	take(): number {
		return this.#list[this.#at++];
	}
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
			output.write_varint(v >>> 0, 0xffffffff);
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
/** Up to here a 64-bit number is encoded without 64-bit operations. */
const SMALL = 0x3fffffff;

function zigzag(v: bigint): bigint {
	return BigInt.asUintN(64, (v << 1n) ^ (v >> 63n));
}

export const pds_sint64: Native<bigint> = {
	serialize(v: bigint, output: Output): void {
		const n = Number(v);
		if (n >= -SMALL && n <= SMALL) {
			writeVarint32(output, (n << 1) ^ (n >> 31));
		} else {
			writeVarint(output, zigzag(v));
		}
	},
	deserialize(input: Input): bigint {
		const low = input.varint();
		if (input.high === 0) {
			return BigInt((low >>> 1) ^ -(low & 1));
		}
		const v = join(low, input.high);
		return (v >> 1n) ^ -(v & 1n);
	},
	size_of(v: bigint): number {
		const n = Number(v);
		if (n >= -SMALL && n <= SMALL) {
			return varint32Size((n << 1) ^ (n >> 31));
		}
		return varintSize(zigzag(v));
	},
};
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

function fixed<T>(
	size: number,
	get: (view: DataView, at: number) => T,
	set: (view: DataView, at: number, v: T) => void,
): Native<T> {
	return {
		serialize(v: T, output: Output): void {
			output.fixed(size, set, v);
		},
		deserialize(input: Input): T {
			return input.fixed(size, get);
		},
		size_of(_v: T): number {
			return size;
		},
	};
}

export const pds_fixed32 = fixed<number>(4, (d, at) => d.getUint32(at, true), (d, at, v) => d.setUint32(at, v, true));
export const pds_fixed64 = fixed<bigint>(
	8,
	(d, at) => d.getBigUint64(at, true),
	(d, at, v) => d.setBigUint64(at, v, true),
);
export const pds_sfixed32 = fixed<number>(4, (d, at) => d.getInt32(at, true), (d, at, v) => d.setInt32(at, v, true));
export const pds_sfixed64 = fixed<bigint>(
	8,
	(d, at) => d.getBigInt64(at, true),
	(d, at, v) => d.setBigInt64(at, v, true),
);
export const pds_float = fixed<number>(4, (d, at) => d.getFloat32(at, true), (d, at, v) => d.setFloat32(at, v, true));
export const pds_double = fixed<number>(8, (d, at) => d.getFloat64(at, true), (d, at, v) => d.setFloat64(at, v, true));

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
