import {
	Input as BytesInput,
	Output as BytesOutput,
	PdsError,
} from '@deltarocks/pds-bytes-runtime';
import { Input, Output } from './bits.ts';

export function bits_serialize<T>(
	v: T,
	output: BytesOutput,
	ser: (v: T, o: Output) => void,
): void {
	const bits = new Output();
	ser(v, bits);
	output.write(bits.into_inner());
}

export function bits_serialize_to<T>(
	v: T,
	output: BytesOutput,
	octets: number,
	ser: (v: T, o: Output) => void,
): void {
	const bits = new Output(octets);
	ser(v, bits);
	if (bits.length > octets * 8) {
		throw new PdsError('InvalidValue');
	}
	const raw = bits.into_inner();
	output.write(raw);
	for (let i = raw.length; i < octets; i++) {
		output.write_byte(0);
	}
}

export function bits_deserialize<T>(
	input: BytesInput,
	de: (i: Input) => T,
): T {
	const start = input.offset;
	const bits = new Input(input.read_rest());
	let value: T;
	try {
		value = de(bits);
	} catch (e) {
		input.rewind(start);
		if (e instanceof PdsError && e.kind === 'NotEnoughData') {
			input.expect(Math.ceil(bits.needed / 8));
		}
		throw e;
	}
	input.rewind(start);
	input.read_bytes(Math.ceil(bits.offset / 8));
	return value;
}

export function bits_deserialize_to<T>(
	input: BytesInput,
	octets: number,
	de: (i: Input) => T,
): T {
	const bits = new Input(input.read_bytes(octets));
	try {
		return de(bits);
	} catch (e) {
		if (e instanceof PdsError && e.kind === 'NotEnoughData') {
			throw new PdsError('InvalidValue');
		}
		throw e;
	}
}

export function octets_serialize<T>(
	v: T,
	output: Output,
	ser: (v: T, o: BytesOutput) => void,
): void {
	const out = new BytesOutput();
	ser(v, out);
	const bytes = out.into_inner();
	for (let i = 0; i < bytes.length; i++) {
		output.write(bytes[i], 8);
	}
}

export function octets_deserialize<T>(
	input: Input,
	de: (i: BytesInput) => T,
): T {
	const start = input.offset;
	let octets = input.aligned();
	if (octets === null) {
		const whole = Math.floor(input.remaining() / 8);
		const realigned = new Uint8Array(whole);
		for (let i = 0; i < whole; i++) {
			realigned[i] = input.read(8);
		}
		input.rewind(start);
		octets = realigned;
	}
	const bytes = new BytesInput(octets);
	let value: T;
	try {
		value = de(bytes);
	} catch (e) {
		if (e instanceof PdsError && e.kind === 'NotEnoughData') {
			throw input.short(bytes.needed * 8);
		}
		throw e;
	}
	input.skip(bytes.offset * 8);
	return value;
}
