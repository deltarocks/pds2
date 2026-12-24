if (new Uint8Array(new Uint16Array([1]).buffer)[0] !== 1) {
	throw new Error('pds-bytes-runtime requires a little-endian platform');
}

export * from './error.ts';
export * from './errors/mod.ts';
export * as errors from './errors/mod.ts';
import * as errors from './errors/mod.ts';

export class Input {
	#view: DataView | undefined;
	#data: Uint8Array;
	#offset = 0;
	#maskAt = -1;
	#mask = 0xff;
	#needed = 0;

	constructor(data: Uint8Array) {
		this.#data = data;
	}

	get offset(): number {
		return this.#offset;
	}

	get needed(): number {
		return this.#needed;
	}

	remaining(): number {
		return Math.max(0, this.#data.length - this.#offset);
	}

	expect(n: number): void {
		if (n > this.remaining()) {
			this.#needed = this.#offset + n;
			throw new errors.NotEnoughData.Error();
		}
	}

	mask_next(and: number): void {
		this.#maskAt = this.#offset;
		this.#mask = and;
	}

	peek(): number {
		if (this.#offset >= this.#data.length) {
			this.#needed = this.#offset + 1;
			throw new errors.NotEnoughData.Error();
		}
		const byte = this.#data[this.#offset];
		return this.#offset === this.#maskAt ? byte & this.#mask : byte;
	}

	read(): number {
		const byte = this.peek();
		this.#offset++;
		return byte;
	}

	skip(): void {
		this.#offset++;
	}

	/** The upper half of the last varint. */
	high = 0;

	/** Reads a varint, whose lower half is returned. */
	varint(): number {
		const data = this.#data;
		let at = this.#offset;
		if (this.#maskAt >= at || at + 10 > data.length && !(data[at] < 0x80)) {
			return this.#varint_slow();
		}
		this.high = 0;
		let b = data[at++];
		let low = b & 0x7f;
		for (let shift = 7; b >= 0x80 && shift < 28; shift += 7) {
			b = data[at++];
			low |= (b & 0x7f) << shift;
		}
		if (b >= 0x80) {
			b = data[at++];
			low |= b << 28;
			let high = (b & 0x7f) >> 4;
			for (let shift = 3; b >= 0x80 && shift < 32; shift += 7) {
				b = data[at++];
				high |= (b & 0x7f) << shift;
			}
			if (b >= 0x80) {
				throw new errors.VarintTooLong.Error();
			}
			this.high = high >>> 0;
		}
		this.#offset = at;
		return low >>> 0;
	}

	#varint_slow(): number {
		let low = 0;
		let high = 0;
		for (let i = 0; i < 10; i++) {
			const b = this.read();
			const bits = b & 0x7f;
			if (i < 4) {
				low |= bits << (7 * i);
			} else if (i === 4) {
				low |= bits << 28;
				high = bits >> 4;
			} else {
				high |= bits << (7 * i - 32);
			}
			if (b < 0x80) {
				this.high = high >>> 0;
				return low >>> 0;
			}
		}
		throw new errors.VarintTooLong.Error();
	}

	rewind(offset: number): void {
		this.#offset = offset;
	}

	read_bytes(n: number): Uint8Array<ArrayBuffer> {
		this.expect(n);
		const start = this.#offset;
		this.#offset = start + n;
		if (this.#maskAt >= start && this.#maskAt < start + n) {
			const out = this.#data.slice(start, start + n);
			out[this.#maskAt - start] &= this.#mask;
			return out;
		}
		return this.#data.subarray(start, start + n) as Uint8Array<ArrayBuffer>;
	}

	copy_bytes(n: number): Uint8Array<ArrayBuffer> {
		this.expect(n);
		const start = this.#offset;
		this.#offset = start + n;
		const out = this.#data.slice(start, start + n);
		if (this.#maskAt >= start && this.#maskAt < start + n) {
			out[this.#maskAt - start] &= this.#mask;
		}
		return out;
	}

	read_rest(): Uint8Array<ArrayBuffer> {
		return this.read_bytes(this.remaining());
	}

	/** Reads a number of `n` bytes. */
	fixed<T>(n: number, get: (view: DataView, at: number) => T): T {
		this.expect(n);
		const start = this.#offset;
		if (this.#maskAt >= start && this.#maskAt < start + n) {
			return get(new DataView(this.read_bytes(n).buffer), 0);
		}
		this.#view ??= new DataView(this.#data.buffer, this.#data.byteOffset, this.#data.byteLength);
		this.#offset = start + n;
		return get(this.#view, start);
	}

	take(n: number): this {
		return this.sub(this.read_bytes(n));
	}

	protected sub(data: Uint8Array): this {
		return new Input(data) as this;
	}
}

export class Output {
	#view: DataView | undefined;
	#buf: Uint8Array<ArrayBuffer>;
	#len = 0;

	constructor(capacity = 64) {
		this.#buf = new Uint8Array(Math.max(0, capacity));
	}

	get length(): number {
		return this.#len;
	}

	reserve(n: number): void {
		if (this.#len + n <= this.#buf.length) {
			return;
		}
		let size = Math.max(this.#buf.length * 2, 64);
		while (size < this.#len + n) {
			size *= 2;
		}
		const next = new Uint8Array(size);
		next.set(this.#buf.subarray(0, this.#len));
		this.#buf = next;
	}

	clear(): void {
		this.#len = 0;
	}

	write(bytes: ArrayLike<number>): void {
		this.reserve(bytes.length);
		this.#buf.set(bytes, this.#len);
		this.#len += bytes.length;
	}

	/** Writes a varint given its halves. */
	write_varint(low: number, high = 0): void {
		this.reserve(10);
		const buf = this.#buf;
		let at = this.#len;
		while (high !== 0) {
			buf[at++] = low & 0x7f | 0x80;
			low = (low >>> 7 | high << 25) >>> 0;
			high >>>= 7;
		}
		while (low >= 0x80) {
			buf[at++] = low & 0x7f | 0x80;
			low >>>= 7;
		}
		buf[at++] = low;
		this.#len = at;
	}

	/** Writes a number of `n` bytes. */
	fixed<T>(n: number, set: (view: DataView, at: number, v: T) => void, v: T): void {
		this.reserve(n);
		if (this.#view?.buffer !== this.#buf.buffer) {
			this.#view = new DataView(this.#buf.buffer, this.#buf.byteOffset, this.#buf.byteLength);
		}
		set(this.#view, this.#len, v);
		this.#len += n;
	}

	/** Leaves a byte for the length of what is written next, which should be below 128. */
	short_len(): number {
		this.write_byte(0);
		return this.#len;
	}

	/** Sets the length left before `start` to that of everything after it. */
	end_short_len(start: number): void {
		const end = this.#len;
		const len = end - start;
		if (len < 0x80) {
			this.#buf[start - 1] = len;
			return;
		}
		this.#len = start - 1;
		const body = this.#buf.slice(start, end);
		this.write_varint(len);
		this.write(body);
	}

	write_string(s: string): void {
		if (s.length > SHORT_STRING) {
			this.reserve(utf8_len(s));
			this.#len += encoder.encodeInto(s, this.#buf.subarray(this.#len)).written;
			return;
		}
		this.reserve(s.length * 3);
		const buf = this.#buf;
		let at = this.#len;
		for (let i = 0; i < s.length; i++) {
			let c = s.charCodeAt(i);
			if (c < 0x80) {
				buf[at++] = c;
				continue;
			}
			if (c < 0x800) {
				buf[at++] = c >> 6 | 0xc0;
				buf[at++] = c & 0x3f | 0x80;
				continue;
			}
			if (c >= 0xd800 && c < 0xe000) {
				const low = c < 0xdc00 ? s.charCodeAt(i + 1) : NaN;
				if (low >= 0xdc00 && low < 0xe000) {
					c = 0x10000 + ((c & 0x3ff) << 10 | low & 0x3ff);
					i++;
					buf[at++] = c >> 18 | 0xf0;
					buf[at++] = c >> 12 & 0x3f | 0x80;
					buf[at++] = c >> 6 & 0x3f | 0x80;
					buf[at++] = c & 0x3f | 0x80;
					continue;
				}
				c = 0xfffd;
			}
			buf[at++] = c >> 12 | 0xe0;
			buf[at++] = c >> 6 & 0x3f | 0x80;
			buf[at++] = c & 0x3f | 0x80;
		}
		this.#len = at;
	}

	write_byte(byte: number): void {
		this.reserve(1);
		this.#buf[this.#len++] = byte & 0xff;
	}

	as_bytes(): Uint8Array<ArrayBuffer> {
		return this.#buf.subarray(0, this.#len);
	}

	into_inner(): Uint8Array<ArrayBuffer> {
		const out = this.#buf.subarray(0, this.#len);
		this.#buf = new Uint8Array(0);
		this.#len = 0;
		return out;
	}
}

export function equal(a: unknown, b: unknown): boolean {
	if (a === b) {
		return true;
	}
	if (
		typeof a !== 'object' || typeof b !== 'object' || a === null || b === null
	) {
		return false;
	}
	if (a instanceof Map || b instanceof Map) {
		if (!(a instanceof Map && b instanceof Map) || a.size !== b.size) {
			return false;
		}
		for (const [k, v] of a) {
			if (!b.has(k) || !equal(v, b.get(k))) {
				return false;
			}
		}
		return true;
	}
	if (ArrayBuffer.isView(a) || Array.isArray(a)) {
		const x = a as ArrayLike<unknown>;
		const y = b as ArrayLike<unknown>;
		if (!(ArrayBuffer.isView(b) || Array.isArray(b)) || x.length !== y.length) {
			return false;
		}
		for (let i = 0; i < x.length; i++) {
			if (!equal(x[i], y[i])) {
				return false;
			}
		}
		return true;
	}
	const ka = Object.keys(a);
	const kb = Object.keys(b);
	if (ka.length !== kb.length) {
		return false;
	}
	const ra = a as Record<string, unknown>;
	const rb = b as Record<string, unknown>;
	return ka.every((k) => Object.hasOwn(rb, k) && equal(ra[k], rb[k]));
}

const encoder = new TextEncoder();
const decoder = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });

/** Up to this length calling the text codecs of the platform costs more than what they save. */
const SHORT_STRING = 48;

/** Bytes which `utf8_encode` gives. */
export function utf8_len(s: string): number {
	let n = s.length;
	for (let i = 0; i < s.length; i++) {
		const c = s.charCodeAt(i);
		if (c < 0x80) {
			continue;
		}
		n += c < 0x800 ? 1 : 2;
		if (c >= 0xd800 && c < 0xdc00) {
			const low = s.charCodeAt(i + 1);
			if (low >= 0xdc00 && low < 0xe000) {
				i++;
			}
		}
	}
	return n;
}

export function utf8_encode(s: string): Uint8Array {
	return encoder.encode(s);
}

export function utf8_decode(bytes: Uint8Array): string {
	if (bytes.length <= SHORT_STRING) {
		let out = "";
		let i = 0;
		while (i < bytes.length && bytes[i] < 0x80) {
			out += String.fromCharCode(bytes[i++]);
		}
		if (i === bytes.length) {
			return out;
		}
	}
	try {
		return decoder.decode(bytes);
	} catch {
		throw new errors.InvalidUtf8.Error();
	}
}

export interface Native<T> {
	serialize(v: T, output: Output): void;
	deserialize(input: Input): T;
	size_of(v: T): number;
}

const scratch = new Uint8Array(8);
const scratchView = new DataView(scratch.buffer);
const scratchSlices: Record<number, Uint8Array<ArrayBuffer>> = {
	2: scratch.subarray(0, 2),
	4: scratch.subarray(0, 4),
	8: scratch,
};

function fixed<T>(
	size: number,
	get: (view: DataView) => T,
	set: (view: DataView, v: T) => void,
): Native<T> {
	const slice = scratchSlices[size];
	return {
		serialize(v: T, output: Output): void {
			set(scratchView, v);
			output.write(slice);
		},
		deserialize(input: Input): T {
			input.expect(size);
			for (let i = 0; i < size; i++) {
				scratch[i] = input.read();
			}
			return get(scratchView);
		},
		size_of(_v: T): number {
			return size;
		},
	};
}

export const pds_u8: Native<number> = {
	serialize(v: number, output: Output): void {
		output.write_byte(v);
	},
	deserialize(input: Input): number {
		return input.read();
	},
	size_of(_v: number): number {
		return 1;
	},
};
export const pds_i8: Native<number> = {
	serialize(v: number, output: Output): void {
		output.write_byte(v);
	},
	deserialize(input: Input): number {
		return (input.read() << 24) >> 24;
	},
	size_of(_v: number): number {
		return 1;
	},
};
export const pds_u16be = fixed<number>(
	2,
	(d) => d.getUint16(0),
	(d, v) => d.setUint16(0, v),
);
export const pds_i16be = fixed<number>(
	2,
	(d) => d.getInt16(0),
	(d, v) => d.setInt16(0, v),
);
export const pds_u32be = fixed<number>(
	4,
	(d) => d.getUint32(0),
	(d, v) => d.setUint32(0, v),
);
export const pds_i32be = fixed<number>(
	4,
	(d) => d.getInt32(0),
	(d, v) => d.setInt32(0, v),
);
export const pds_u64be = fixed<bigint>(
	8,
	(d) => d.getBigUint64(0),
	(d, v) => d.setBigUint64(0, v),
);
export const pds_i64be = fixed<bigint>(
	8,
	(d) => d.getBigInt64(0),
	(d, v) => d.setBigInt64(0, v),
);
export const pds_f32be = fixed<number>(
	4,
	(d) => d.getFloat32(0),
	(d, v) => d.setFloat32(0, v),
);
export const pds_f64be = fixed<number>(
	8,
	(d) => d.getFloat64(0),
	(d, v) => d.setFloat64(0, v),
);

export const pds_u16le = fixed<number>(
	2,
	(d) => d.getUint16(0, true),
	(d, v) => d.setUint16(0, v, true),
);
export const pds_i16le = fixed<number>(
	2,
	(d) => d.getInt16(0, true),
	(d, v) => d.setInt16(0, v, true),
);
export const pds_u32le = fixed<number>(
	4,
	(d) => d.getUint32(0, true),
	(d, v) => d.setUint32(0, v, true),
);
export const pds_i32le = fixed<number>(
	4,
	(d) => d.getInt32(0, true),
	(d, v) => d.setInt32(0, v, true),
);
export const pds_u64le = fixed<bigint>(
	8,
	(d) => d.getBigUint64(0, true),
	(d, v) => d.setBigUint64(0, v, true),
);
export const pds_i64le = fixed<bigint>(
	8,
	(d) => d.getBigInt64(0, true),
	(d, v) => d.setBigInt64(0, v, true),
);
export const pds_f32le = fixed<number>(
	4,
	(d) => d.getFloat32(0, true),
	(d, v) => d.setFloat32(0, v, true),
);
export const pds_f64le = fixed<number>(
	8,
	(d) => d.getFloat64(0, true),
	(d, v) => d.setFloat64(0, v, true),
);

export function swap16(buf: ArrayBuffer): void {
	const view = new Uint16Array(buf);
	for (let i = 0; i < view.length; i++) {
		const v = view[i];
		view[i] = (v >> 8) | (v << 8);
	}
}

export function swap32(buf: ArrayBuffer): void {
	const view = new Uint32Array(buf);
	for (let i = 0; i < view.length; i++) {
		const v = view[i];
		view[i] =
			((v & 0xff) << 24) |
			((v & 0xff00) << 8) |
			((v >>> 8) & 0xff00) |
			(v >>> 24);
	}
}

export function swap64(buf: ArrayBuffer): void {
	const view = new Uint32Array(buf);
	for (let i = 0; i < view.length; i += 2) {
		const lo = view[i];
		const hi = view[i + 1];
		view[i] =
			((hi & 0xff) << 24) |
			((hi & 0xff00) << 8) |
			((hi >>> 8) & 0xff00) |
			(hi >>> 24);
		view[i + 1] =
			((lo & 0xff) << 24) |
			((lo & 0xff00) << 8) |
			((lo >>> 8) & 0xff00) |
			(lo >>> 24);
	}
}

export const pds_bool: Native<boolean> = {
	serialize(v: boolean, output: Output): void {
		output.write_byte(v ? 1 : 0);
	},
	deserialize(input: Input): boolean {
		return input.read() !== 0;
	},
	size_of(_v: boolean): number {
		return 1;
	},
};

export const pds_void: Native<null> = {
	serialize(_v: null, _output: Output): void {},
	deserialize(_input: Input): null {
		return null;
	},
	size_of(_v: null): number {
		return 0;
	},
};

function readVaru32(input: Input): number {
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
	if (b >= 0x10) {
		throw new errors.IntegerOverflow.Error();
	}
	return (out | (b << 28)) >>> 0;
}

function writeVaru32(output: Output, value: number): void {
	let v = value >>> 0;
	while (v >= 0x80) {
		output.write_byte((v & 0x7f) | 0x80);
		v >>>= 7;
	}
	output.write_byte(v);
}

function varu32Size(value: number): number {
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

function readVaru64(input: Input): bigint {
	const first = input.read();
	if (first < 0x80) {
		return BigInt(first);
	}
	let out = BigInt(first & 0x7f);
	for (let i = 1; i < 10; i++) {
		const b = input.read();
		out |= BigInt(b & 0x7f) << BigInt(7 * i);
		if (b < 0x80) {
			return BigInt.asUintN(64, out);
		}
	}
	throw new errors.VarintTooLong.Error();
}

function writeVaru64(output: Output, value: bigint): void {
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

function varu64Size(value: bigint): number {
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

export const pds_varu32: Native<number> = {
	serialize(v: number, output: Output): void {
		writeVaru32(output, v);
	},
	deserialize: readVaru32,
	size_of: varu32Size,
};

export const pds_varu64: Native<bigint> = {
	serialize(v: bigint, output: Output): void {
		writeVaru64(output, v);
	},
	deserialize: readVaru64,
	size_of: varu64Size,
};

export const pds_vari32: Native<number> = {
	serialize(v: number, output: Output): void {
		writeVaru32(output, ((v << 1) ^ (v >> 31)) >>> 0);
	},
	deserialize(input: Input): number {
		const n = readVaru32(input);
		return (n >>> 1) ^ -(n & 1);
	},
	size_of(v: number): number {
		return varu32Size(((v << 1) ^ (v >> 31)) >>> 0);
	},
};

export const pds_vari64: Native<bigint> = {
	serialize(v: bigint, output: Output): void {
		writeVaru64(output, BigInt.asUintN(64, (v << 1n) ^ (v >> 63n)));
	},
	deserialize(input: Input): bigint {
		const n = readVaru64(input);
		return (n >> 1n) ^ -(n & 1n);
	},
	size_of(v: bigint): number {
		return varu64Size(BigInt.asUintN(64, (v << 1n) ^ (v >> 63n)));
	},
};
