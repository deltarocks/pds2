import { assert, assertEquals } from "@std/assert";
import { equal, Input, Output } from "./pds.ts";
import * as pds_Branch from "./generated/Branch.ts";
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
	pds_Branch.deserialize_extend(new Input(new Uint8Array([0x0a, 0x02, 0x10, 0x08])), merged);
	assertEquals([merged.root.id, merged.root.tag], [3, 8]);
});
