import { PdsError } from '@deltarocks/pds-bytes-runtime';
import type { Input, Output } from './bits.ts';

export const PAD = 0x2b;
const PAD32 = 0x2b2b2b2b;

/**
 * Packed bit pattern with a leading sentinel `1` bit:
 * - `1..=31` bits: `number`, e.g. `0b1_01` (`'b01`), length `31 - Math.clz32(p)`.
 * - `>= 32` bits: `bigint`, e.g. `0b1_...n`.
 */
export type BitPattern = number | bigint;

export function pad_bit(position: number): boolean {
	return ((PAD >> (7 - (position & 7))) & 1) === 1;
}

function padBits(position: number, len: number): number {
	const s = position & 7;
	const rot = s === 0 ? PAD32 : ((PAD32 << s) | (PAD32 >>> (32 - s)));
	return rot >>> (32 - len);
}

function bigintLen(p: bigint): number {
	let len = 0;
	let v = p;
	while (v > 0xffff_ffffn) {
		v >>= 32n;
		len += 32;
	}
	return len + (31 - Math.clz32(Number(v)));
}

function matchPattern(
	input: Input,
	p: BitPattern,
	lh: boolean,
): { matched: true } | { matched: false; missing: number } {
	if (typeof p === 'number') {
		const len = 31 - Math.clz32(p);
		const mask = 0xffff_ffff >>> (32 - len);
		const pos = input.position;
		const expected = ((p & mask) ^ (lh ? padBits(pos, len) : 0)) >>> 0;
		const rem = input.remaining();
		if (rem >= len) {
			if (input.read(len) === expected) {
				return { matched: true };
			}
			return { matched: false, missing: 0 };
		}
		if (rem === 0) {
			return { matched: false, missing: len };
		}
		const prefix = expected >>> (len - rem);
		if (input.read(rem) === prefix) {
			return { matched: false, missing: len };
		}
		return { matched: false, missing: 0 };
	}

	const len = bigintLen(p);
	for (let i = 0; i < len; i++) {
		if (input.remaining() === 0) {
			return { matched: false, missing: len };
		}
		const at = input.position;
		const expected = ((p >> BigInt(len - 1 - i)) & 1n) === 1n;
		const sym = expected !== (lh && pad_bit(at));
		if (input.read_bit() !== sym) {
			return { matched: false, missing: 0 };
		}
	}
	return { matched: true };
}

function choose_with(
	input: Input,
	patterns: readonly BitPattern[],
	lh: boolean,
): number {
	const at = input.offset;
	let missing = 0;
	for (let i = 0; i < patterns.length; i++) {
		const res = matchPattern(input, patterns[i], lh);
		if (res.matched) {
			return i;
		}
		if (res.missing > 0) {
			missing = Math.max(missing, res.missing);
		}
		input.rewind(at);
	}
	if (missing > 0) {
		throw input.short(missing);
	}
	throw new PdsError('InvalidValue');
}

export function choose(
	input: Input,
	patterns: readonly BitPattern[],
): number {
	return choose_with(input, patterns, false);
}

export function choose_lh(
	input: Input,
	patterns: readonly BitPattern[],
): number {
	return choose_with(input, patterns, true);
}

function accepted(fn: () => number): boolean {
	try {
		fn();
		return true;
	} catch (e) {
		if (e instanceof PdsError && e.kind === 'InvalidValue') {
			return false;
		}
		throw e;
	}
}

export function accept(input: Input, pattern: BitPattern): boolean {
	return accepted(() => choose(input, [pattern]));
}

export function accept_lh(input: Input, pattern: BitPattern): boolean {
	return accepted(() => choose_lh(input, [pattern]));
}

export function write_bits(output: Output, bits: BitPattern): void {
	if (typeof bits === 'number') {
		const len = 31 - Math.clz32(bits);
		const mask = 0xffff_ffff >>> (32 - len);
		output.write((bits & mask) >>> 0, len);
		return;
	}
	const len = bigintLen(bits);
	for (let left = len; left > 0;) {
		const take = Math.min(left, 64);
		const mask = (1n << BigInt(take)) - 1n;
		output.write_u64((bits >> BigInt(left - take)) & mask, take);
		left -= take;
	}
}

export function write_lh(output: Output, bits: BitPattern): void {
	if (typeof bits === 'number') {
		const len = 31 - Math.clz32(bits);
		const mask = 0xffff_ffff >>> (32 - len);
		const val = ((bits & mask) ^ padBits(output.length, len)) >>> 0;
		output.write(val, len);
		return;
	}
	const len = bigintLen(bits);
	for (let i = 0; i < len; i++) {
		const bit = ((bits >> BigInt(len - 1 - i)) & 1n) === 1n;
		output.write_bit(bit !== pad_bit(output.length));
	}
}

export function write_zeros(output: Output, n: number): void {
	let left = n;
	while (left > 0) {
		const take = Math.min(left, 32);
		output.write(0, take);
		left -= take;
	}
}

export function write_padding(output: Output): void {
	const rem = output.length & 7;
	if (rem !== 0) {
		write_padding_to(output, output.length + (8 - rem));
	}
}

export function write_padding_to(output: Output, end: number): void {
	while (output.length < end) {
		const take = Math.min(end - output.length, 31);
		output.write(padBits(output.length, take), take);
	}
}

export function skip_padding(input: Input): void {
	input.rest();
}
