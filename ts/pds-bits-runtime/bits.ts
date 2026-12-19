import { errors, PdsError } from '@deltarocks/pds-bytes-runtime';

export class Input {
	#data: Uint8Array;
	#base: number;
	#end: number;
	#offset = 0;
	#needed = 0;

	constructor(data: Uint8Array, bits?: number, base = 0) {
		this.#data = data;
		this.#base = base;
		const limit = data.length * 8;
		this.#end = bits === undefined ? limit : Math.min(base + bits, limit);
	}

	static with_len(data: Uint8Array, bits: number): Input {
		return new Input(data, bits, 0);
	}

	get offset(): number {
		return this.#offset;
	}

	get position(): number {
		return this.#base + this.#offset;
	}

	remaining(): number {
		return Math.max(0, this.#end - this.position);
	}

	get needed(): number {
		return this.#needed;
	}

	short(n: number): PdsError {
		this.#needed = this.#offset + n;
		return new errors.NotEnoughData.Error();
	}

	expect(n: number): void {
		if (n > this.remaining()) {
			throw this.short(n);
		}
	}

	rewind(offset: number): void {
		this.#offset = offset;
	}

	skip(n: number): void {
		this.expect(n);
		this.#offset += n;
	}

	read(n: number): number {
		if (n < 0 || n > 53) {
			throw new RangeError(`${n} bits don't fit a JS safe integer`);
		}
		this.expect(n);
		let at = this.position;
		let left = n;
		let out = 0;
		while (left > 0) {
			const used = at & 7;
			const take = Math.min(8 - used, left);
			const byte = this.#data[at >> 3];
			const bits = (byte >>> (8 - used - take)) & ((1 << take) - 1);
			out = out * (1 << take) + bits;
			at += take;
			left -= take;
		}
		this.#offset += n;
		return out;
	}

	read_u64(n: number): bigint {
		if (n < 0 || n > 64) {
			throw new RangeError(`${n} bits don't fit a u64`);
		}
		this.expect(n);
		let at = this.position;
		let left = n;
		let out = 0n;
		while (left > 0) {
			const used = at & 7;
			const take = Math.min(8 - used, left);
			const byte = this.#data[at >> 3];
			const bits = (byte >>> (8 - used - take)) & ((1 << take) - 1);
			out = (out << BigInt(take)) | BigInt(bits);
			at += take;
			left -= take;
		}
		this.#offset += n;
		return out;
	}

	read_bit(): boolean {
		return this.read(1) === 1;
	}

	take(n: number): Input {
		this.expect(n);
		const base = this.position;
		this.#offset += n;
		return new Input(this.#data, n, base);
	}

	rest(): Input {
		return this.take(this.remaining());
	}

	aligned(): Uint8Array<ArrayBuffer> | null {
		const at = this.position;
		if ((at & 7) !== 0) {
			return null;
		}
		return this.#data.subarray(at >> 3, this.#end >> 3) as Uint8Array<
			ArrayBuffer
		>;
	}
}

export class Output {
	#buf: Uint8Array<ArrayBuffer>;
	#len = 0;

	constructor(capacity = 16) {
		this.#buf = new Uint8Array(Math.max(0, capacity));
	}

	get length(): number {
		return this.#len;
	}

	is_empty(): boolean {
		return this.#len === 0;
	}

	#ensureByte(index: number): void {
		if (index < this.#buf.length) {
			return;
		}
		let size = Math.max(this.#buf.length * 2, 16);
		while (size <= index) {
			size *= 2;
		}
		const next = new Uint8Array(size);
		next.set(this.#buf);
		this.#buf = next;
	}

	write(v: number, n: number): void {
		if (n < 0 || n > 53) {
			throw new RangeError(`${n} bits don't fit a JS safe integer`);
		}
		if (n === 0) {
			return;
		}
		let left = n;
		while (left > 0) {
			const used = this.#len & 7;
			const byteIdx = this.#len >> 3;
			if (used === 0) {
				this.#ensureByte(byteIdx);
				this.#buf[byteIdx] = 0;
			}
			const free = 8 - used;
			const take = Math.min(free, left);
			const shift = left - take;
			const shifted = shift < 32 ? (v >>> shift) : Math.floor(v / (2 ** shift));
			const bits = shifted & ((1 << take) - 1);
			this.#buf[byteIdx] |= bits << (free - take);
			this.#len += take;
			left -= take;
		}
	}

	write_u64(v: bigint, n: number): void {
		if (n < 0 || n > 64) {
			throw new RangeError(`${n} bits don't fit a u64`);
		}
		let left = n;
		while (left > 0) {
			const used = this.#len & 7;
			const byteIdx = this.#len >> 3;
			if (used === 0) {
				this.#ensureByte(byteIdx);
				this.#buf[byteIdx] = 0;
			}
			const free = 8 - used;
			const take = Math.min(free, left);
			const mask = (1n << BigInt(take)) - 1n;
			const bits = Number((v >> BigInt(left - take)) & mask);
			this.#buf[byteIdx] |= bits << (free - take);
			this.#len += take;
			left -= take;
		}
	}

	write_bit(bit: boolean): void {
		this.write(bit ? 1 : 0, 1);
	}

	into_inner(): Uint8Array<ArrayBuffer> {
		const bytes = Math.ceil(this.#len / 8);
		const out = this.#buf.subarray(0, bytes);
		this.#buf = new Uint8Array(0);
		this.#len = 0;
		return out;
	}
}
