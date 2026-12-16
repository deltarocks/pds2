import { PdsError } from '@deltarocks/pds-bytes-runtime';
import type { Input, Output } from './bits.ts';

export const PAD = 0x2b;

export function pad_bit(position: number): boolean {
	return ((PAD >> (7 - (position % 8))) & 1) === 1;
}

function symbol(position: number, bit: boolean, lh: boolean): boolean {
	return bit !== (lh && pad_bit(position));
}

function prefix(
	input: Input,
	pattern: string,
	lh: boolean,
): { matched: true } | { matched: false; missing: number } {
	for (let i = 0; i < pattern.length; i++) {
		if (input.remaining() === 0) {
			return { matched: false, missing: pattern.length - i };
		}
		const at = input.position;
		const bit = input.read_bit();
		const expected = pattern.charCodeAt(i) === 49;
		if (bit !== symbol(at, expected, lh)) {
			return { matched: false, missing: 0 };
		}
	}
	return { matched: true };
}

function choose_with(
	input: Input,
	patterns: readonly string[],
	lh: boolean,
): number {
	const at = input.offset;
	let missing = 0;
	for (let i = 0; i < patterns.length; i++) {
		const res = prefix(input, patterns[i], lh);
		if (res.matched) {
			return i;
		}
		if (res.missing > 0) {
			missing = Math.max(missing, input.offset - at + res.missing);
		}
		input.rewind(at);
	}
	if (missing > 0) {
		throw input.short(missing);
	}
	throw new PdsError('InvalidValue');
}

export function choose(input: Input, patterns: readonly string[]): number {
	return choose_with(input, patterns, false);
}

export function choose_lh(input: Input, patterns: readonly string[]): number {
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

export function accept(input: Input, pattern: string): boolean {
	return accepted(() => choose(input, [pattern]));
}

export function accept_lh(input: Input, pattern: string): boolean {
	return accepted(() => choose_lh(input, [pattern]));
}

export function write_bits(output: Output, bits: string): void {
	for (let i = 0; i < bits.length; i++) {
		output.write_bit(bits.charCodeAt(i) === 49);
	}
}

export function write_lh(output: Output, bits: string): void {
	for (let i = 0; i < bits.length; i++) {
		const position = output.length;
		output.write_bit(symbol(position, bits.charCodeAt(i) === 49, true));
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
	const rem = output.length % 8;
	if (rem !== 0) {
		write_padding_to(output, output.length + (8 - rem));
	}
}

export function write_padding_to(output: Output, end: number): void {
	while (output.length < end) {
		output.write_bit(pad_bit(output.length));
	}
}

export function skip_padding(input: Input): void {
	input.rest();
}
