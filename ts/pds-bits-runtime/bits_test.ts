import { assert, assertEquals, assertThrows } from '@std/assert';
import {
	Input as BytesInput,
	Output as BytesOutput,
	errors,
	PdsError,
} from '@deltarocks/pds-bytes-runtime';
import { cross, csn1, Input, Output } from './mod.ts';

Deno.test('reads msb first across octets', () => {
	const input = new Input(new Uint8Array([0b1011_0011, 0b0101_1111, 0xff]));
	assertEquals(input.read(3), 0b101);
	assertEquals(input.read(7), 0b100_1101);
	assertEquals(input.offset, 10);
	assertEquals(input.read_bit(), false);
	assertEquals(input.read(13), 0b1_1111_1111_1111);
	assertEquals(input.remaining(), 0);
});

Deno.test('reads whole 64-bit words', () => {
	const bytes = new Uint8Array([
		0x01,
		0x23,
		0x45,
		0x67,
		0x89,
		0xab,
		0xcd,
		0xef,
	]);
	const input = new Input(bytes);
	assertEquals(input.read_u64(64), 0x0123_4567_89ab_cdefn);
	const allOnes = new Input(new Uint8Array(9).fill(0xff));
	allOnes.read(4);
	assertEquals(allOnes.read_u64(64), 0xffff_ffff_ffff_ffffn);
});

Deno.test('writes what it reads', () => {
	const out = new Output();
	out.write(0b101, 3);
	out.write(0b100_1101, 7);
	out.write_bit(false);
	out.write(0x1fff, 13);
	out.write_u64(0x0123_4567_89ab_cdefn, 64);
	assertEquals(out.length, 88);
	const bytes = out.into_inner();
	assertEquals(
		bytes.subarray(0, 3),
		new Uint8Array([0b1011_0011, 0b0101_1111, 0xff]),
	);
	const input = new Input(bytes);
	input.skip(24);
	assertEquals(input.read_u64(64), 0x0123_4567_89ab_cdefn);
});

Deno.test('shortfalls record how many bits the input needs', () => {
	const input = new Input(new Uint8Array([0xff]));
	input.read(3);
	const err1 = assertThrows(() => input.read(6), PdsError);
	assert(err1 instanceof errors.NotEnoughData.Error);
	assertEquals(input.needed, 9);
	assertEquals(input.offset, 3);
	const err2 = assertThrows(() => input.expect(40), PdsError);
	assert(err2 instanceof errors.NotEnoughData.Error);
	assertEquals(input.needed, 43);
});

Deno.test('taken inputs keep their absolute position', () => {
	const input = new Input(new Uint8Array([0b0000_0110, 0b1000_0000]));
	input.skip(5);
	const sub = input.take(4);
	assertEquals(input.offset, 9);
	assertEquals(sub.position, 5);
	assertEquals(sub.read(4), 0b1101);
	const err = assertThrows(() => sub.read_bit(), PdsError);
	assert(err instanceof errors.NotEnoughData.Error);
	assertEquals(input.rest().remaining(), 7);
	assertEquals(input.remaining(), 0);
});

Deno.test('L and H follow the padding pattern', () => {
	const out = new Output();
	csn1.write_lh(out, 0b1_00000000);
	csn1.write_lh(out, 0b1_11111111);
	csn1.write_bits(out, 0b1_01);
	csn1.write_lh(out, 0b1_01);
	assertEquals(out.into_inner(), new Uint8Array([0x2b, 0xd4, 0b0111_0000]));
	const input = new Input(new Uint8Array([0x2b, 0x2b]));
	input.skip(3);
	assert(csn1.accept_lh(input, 0b1_000));
	assert(!csn1.accept_lh(input, 0b1_1));
	assertEquals(input.offset, 6);
});

Deno.test('padding fills the octet with L', () => {
	const out = new Output();
	out.write(0b111, 3);
	csn1.write_padding(out);
	csn1.write_padding(out);
	assertEquals(out.into_inner(), new Uint8Array([0b1110_1011]));
});

Deno.test('choose tells mismatch from shortage', () => {
	const input = new Input(new Uint8Array([0b0110_0000]));
	assertEquals(csn1.choose(input, [0b1_1, 0b1_00, 0b1_01]), 2);
	assertEquals(input.offset, 2);
	const err1 = assertThrows(
		() => csn1.choose(input, [0b1_0, 0b1_11]),
		PdsError,
	);
	assert(err1 instanceof errors.NoArmMatched.Error);
	assertEquals(input.offset, 2);
	const short = Input.with_len(new Uint8Array([0b1100_0000]), 2);
	const err2 = assertThrows(
		() => csn1.choose(short, [0b1_0, 0b1_111]),
		PdsError,
	);
	assert(err2 instanceof errors.NotEnoughData.Error);
	assertEquals(short.needed, 3);
	assertEquals(short.offset, 0);
});

Deno.test('bigint patterns handle 32+ bit patterns', () => {
	const pat = 0b1_1010_0101_1111_0000_0000_1111_0101_1010_11n; // 34 bits
	const out = new Output();
	csn1.write_bits(out, pat);
	assertEquals(out.length, 34);
	const input = new Input(out.into_inner(), 34);
	assertEquals(csn1.choose(input, [0b1_0, pat]), 1);
	assertEquals(input.offset, 34);
});

Deno.test('bits in bytes take whole octets', () => {
	const out = new BytesOutput();
	cross.bits_serialize(0b101, out, (v, o) => o.write(v, 3));
	out.write_byte(0xff);
	const data = out.into_inner();
	assertEquals(data, new Uint8Array([0b1010_0000, 0xff]));
	const input = new BytesInput(data);
	const v = cross.bits_deserialize(input, (i) => i.read(3));
	assertEquals([v, input.offset], [0b101, 1]);
	const short = new BytesInput(data.subarray(0, 1));
	assertThrows(
		() => cross.bits_deserialize(short, (i) => i.read(12)),
		PdsError,
	);
	assertEquals(short.needed, 2);
	const out2 = new BytesOutput();
	assertThrows(
		() => cross.bits_serialize_to(0, out2, 1, (_v, o) => o.write(0, 9)),
		PdsError,
	);
});

Deno.test('bytes in bits realign when unaligned', () => {
	const u16Be = (v: number, o: BytesOutput) => {
		o.write_byte((v >>> 8) & 0xff);
		o.write_byte(v & 0xff);
	};
	const u16From = (i: BytesInput) => (i.read() << 8) | i.read();
	const out = new Output();
	out.write(1, 1);
	cross.octets_serialize(0xabcd, out, u16Be);
	out.write(0b1111111, 7);
	const data = out.into_inner();
	assertEquals(data, new Uint8Array([0b1101_0101, 0b1110_0110, 0b1111_1111]));
	const input = new Input(data);
	assert(input.read_bit());
	assertEquals(cross.octets_deserialize(input, u16From), 0xabcd);
	assertEquals(input.offset, 17);
	const aligned = new Input(new Uint8Array([0x12, 0x34, 0x56]));
	assertEquals(cross.octets_deserialize(aligned, u16From), 0x1234);
	assertEquals(aligned.offset, 16);
	const short = new Input(new Uint8Array([0x12]));
	assertThrows(() => cross.octets_deserialize(short, u16From), PdsError);
	assertEquals(short.needed, 16);
});
