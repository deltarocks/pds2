import { assert, assertEquals, assertThrows } from "@std/assert";
import { equal, Input, Output, PdsError, swap16, swap32, swap64 } from "./pds.ts";
import * as pds_BigFixedArrays from "./generated/BigFixedArrays.ts";
import * as pds_Branch from "./generated/Branch.ts";
import * as pds_EndianArrays from "./generated/EndianArrays.ts";
import * as pds_FixedArrays from "./generated/FixedArrays.ts";
import * as pds_FlatSlot from "./generated/FlatSlot.ts";
import * as pds_KeyedLoop from "./generated/KeyedLoop.ts";
import * as pds_LegacyCooldown from "./generated/LegacyCooldown.ts";
import * as pds_LegacySlot from "./generated/LegacySlot.ts";
import * as pds_PackedBlock from "./generated/PackedBlock.ts";
import * as pds_PackedKeyLoop from "./generated/PackedKeyLoop.ts";
import * as pds_Widened from "./generated/Widened.ts";
import * as sample_flags from "./generated/sample_flags.ts";

type Codec<T> = {
	deserialize(input: Input): T;
	serialize(v: T, output: Output): void;
};

function roundtrip<T>(codec: Codec<T>, bytes: number[]): T {
	const input = new Input(new Uint8Array(bytes));
	const v = codec.deserialize(input);
	assertEquals(input.remaining(), 0);
	const out = new Output();
	codec.serialize(v, out);
	assertEquals([...out.into_inner()], bytes);
	return v;
}

Deno.test("explicit cast widens before multiplying", () => {
	const bytes = [200, ...Array.from({ length: 800 }, (_, i) => i & 0xff)];
	assertEquals(roundtrip(pds_Widened, bytes).items.length, 400);
});

Deno.test("chained constants construct schema values", () => {
	const out = new Output();
	sample_flags.serialize(sample_flags.value(), out);
	assertEquals([...out.into_inner()], [1, 0, 1]);
});

Deno.test("equal compares map entries", () => {
	assert(equal(new Map([["a", 1]]), new Map([["a", 1]])));
	assert(!equal(new Map([["a", 1]]), new Map([["a", 2]])));
	assert(!equal(new Map([["a", 1]]), new Map()));
	assert(!equal(new Map(), {}));
});

Deno.test("protobuf doubles keep negative zero", () => {
	const zeros = pds_Branch.deserialize(new Input(new Uint8Array([0x0a, 0x02, 0x08, 0x01])));
	const negative = new Output();
	pds_Branch.serialize({ ...zeros, weight: -0 }, negative);
	const bytes = negative.into_inner();
	assertEquals(bytes.length, 4 + 9);
	assert(Object.is(pds_Branch.deserialize(new Input(bytes)).weight, -0));
});

Deno.test("protobuf messages extend decoded values", () => {
	const split = new Uint8Array([
		0x0a, 0x02, 0x10, 0x04, 0x0a, 0x02, 0x08, 0x03, 0x12, 0x02, 0x10, 0x07, 0x12, 0x02, 0x08,
		0x09, 0x38, 0x05, 0x32, 0x02, 0x10, 0x01, 0x32, 0x02, 0x08, 0x02,
	]);
	const merged = pds_Branch.deserialize(new Input(split));
	pds_Branch.deserialize_extend_bytes(new Input(new Uint8Array([0x0a, 0x02, 0x10, 0x08])), merged);
	assertEquals([merged.root.id, merged.root.tag], [3, 8]);
});

Deno.test("swap helpers reverse multi-byte lanes", () => {
	const b16 = new Uint8Array([0x01, 0x02, 0xab, 0xcd]);
	swap16(b16.buffer);
	assertEquals([...b16], [0x02, 0x01, 0xcd, 0xab]);

	const b32 = new Uint8Array([0x01, 0x02, 0x03, 0x04, 0xde, 0xad, 0xbe, 0xef]);
	swap32(b32.buffer);
	assertEquals([...b32], [0x04, 0x03, 0x02, 0x01, 0xef, 0xbe, 0xad, 0xde]);

	const b64 = new Uint8Array([0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]);
	swap64(b64.buffer);
	assertEquals([...b64], [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]);
});

Deno.test("endian arrays copy independently, preserve -0, and track shortfalls", () => {
	const value: pds_EndianArrays.Ty = {
		n: 2,
		bytes_i8: new Int8Array([-128, 127]),
		be16: new Uint16Array([0x0102, 0xfedc]),
		le16: new Uint16Array([0x0102, 0xfedc]),
		be32: new Int32Array([-1, 0x12345678]),
		le32: new Int32Array([-1, 0x12345678]),
		be64: new BigUint64Array([0x0102030405060708n, 0xfedcba9876543210n]),
		le64: new BigUint64Array([0x0102030405060708n, 0xfedcba9876543210n]),
		bef32: new Float32Array([1.5, -0]),
		lef32: new Float32Array([1.5, -0]),
		bef64: new Float64Array([-3.25, -0]),
		lef64: new Float64Array([-3.25, -0]),
	};
	const out = new Output();
	pds_EndianArrays.serialize(value, out);
	const wire = out.into_inner();
	assertEquals(pds_EndianArrays.size_of(value), wire.length);

	const input = new Input(wire);
	const decoded = pds_EndianArrays.deserialize(input);
	assertEquals(input.remaining(), 0);
	assertEquals(decoded, value);
	assert(Object.is(decoded.bef32[1], -0));
	assert(Object.is(decoded.lef32[1], -0));
	assert(Object.is(decoded.bef64[1], -0));
	assert(Object.is(decoded.lef64[1], -0));

	// Mutating the source wire buffer does not affect decoded arrays.
	wire.fill(0);
	assertEquals(decoded.be16[0], 0x0102);
	assertEquals(decoded.le16[0], 0x0102);

	// Short input sets `needed` accurately.
	const short = new Input(new Uint8Array([2, 1, 2, 3]));
	assertThrows(() => pds_EndianArrays.deserialize(short), PdsError);
	assertEquals(short.needed, 1 + 2 + 4);
});

Deno.test("fixed-size arrays roundtrip and validate length on serialize", () => {
	const big: pds_BigFixedArrays.Ty = {
		raw: Uint8Array.from({ length: 130 }, (_, i) => i & 0xff),
		le16: Uint16Array.from({ length: 129 }, (_, i) => (i * 0x0101) & 0xffff),
	};
	const out = new Output();
	pds_BigFixedArrays.serialize(big, out);
	const wire = out.into_inner();
	assertEquals(wire.length, 130 + 129 * 2);
	assertEquals(pds_BigFixedArrays.size_of(big), wire.length);
	const input = new Input(wire);
	assertEquals(pds_BigFixedArrays.deserialize(input), big);
	assertEquals(input.remaining(), 0);

	assertThrows(
		() =>
			pds_FixedArrays.serialize(
				{
					raw: new Uint8Array([1, 2, 3]), // wrong length (needs 4)
					signed: new Int8Array(4),
					be16: new Uint16Array(3),
					le16: new Uint16Array(4),
					empty: new Uint32Array(0),
					nested: [new Uint16Array(3), new Uint16Array(3)],
				},
				new Output(),
			),
		PdsError,
	);
});

Deno.test("computed fields are built from split wire fields", () => {
	const held = roundtrip(pds_LegacySlot, [35, 0, 2, 14, 0]);
	assertEquals(held, { kind: "default", value: { count: 2, item: { id: 35, damage: 14 } } });
	assertEquals(pds_LegacySlot.size_of(held), 5);
	assertEquals(roundtrip(pds_LegacySlot, [255, 255]), { kind: "empty" });
	assertThrows(() =>
		pds_LegacySlot.serialize(
			{ kind: "default", value: { count: 2, item: { id: -1, damage: 0 } } },
			new Output(),
		), PdsError);
	const cooldown = roundtrip(pds_LegacyCooldown, [35, 0, 9]);
	assertEquals(cooldown, { item: { id: 35, damage: 0 }, ticks: 9 });
	assertThrows(() =>
		pds_LegacyCooldown.serialize({ item: { id: 35, damage: 14 }, ticks: 9 }, new Output()), PdsError);
});

Deno.test("packed fields split into parts", () => {
	const v = roundtrip(pds_PackedBlock, [0xbe, 0x04]);
	assertEquals(v, { block: { id: 35, metadata: 14 } });
	for (const bytes of [[0xff, 0xff, 0xff, 0xff, 0x0f], [0x80, 0x80, 0x80, 0x01]]) {
		assertThrows(() => pds_PackedBlock.deserialize(new Input(new Uint8Array(bytes))), PdsError);
	}
	assertThrows(() => pds_PackedBlock.serialize({ block: { id: 35, metadata: 17 } }, new Output()), PdsError);
});

Deno.test("nominal types are cast from other encodings", () => {
	const v = roundtrip(pds_FlatSlot, [44, 1, 2]);
	assert(v.kind === "default" && v.value.item === 300 && v.value.count === 2);
});

Deno.test("a loop has no more entries than keys", () => {
	const wire = (entries: number, end: number) => [...Array.from({ length: entries }, () => [1, 9]).flat(), end];
	roundtrip(pds_KeyedLoop, wire(255, 255));
	roundtrip(pds_PackedKeyLoop, wire(32, 127));
	assertThrows(() => pds_KeyedLoop.deserialize(new Input(new Uint8Array(wire(256, 255)))), PdsError);
	assertThrows(() => pds_PackedKeyLoop.deserialize(new Input(new Uint8Array(wire(33, 127)))), PdsError);
	const entry = { key: 1, value: 9 };
	assertThrows(() => pds_KeyedLoop.serialize(Array.from({ length: 256 }, () => entry), new Output()), PdsError);
});
