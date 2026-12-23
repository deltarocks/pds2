use std::collections::BTreeMap;

use heck::ToUpperCamelCase as _;
use lang_tests::generated;
use pds2_core::generator::rust::size;
use pds2_core::mir;
use pds2_core::module::{ModuleSpec, parse_program};

macro_rules! real {
	($($name:ident),* $(,)?) => {
		[$((stringify!($name), size_of::<generated::$name>() as u64)),*]
	};
}

const REAL: &[(&str, u64)] = &real![
	AFew, Aligned, AlignedData, AlignedFixed, Arguments, Asserted, AssertionFailed,
	BigFixedArrays, Blob, Bool, BoolArraySized3, BoundWords, BoundedPercent, Branch,
	BufferInlineSmallU64, BufferInlineU64le, BufferInlineU8, Bytes, Choice,
	ChoiceArrayInlineU8, ChoiceArraySized2, ChoiceList, Choices, Closed, Counted, CountedFew, Crowd,
	Double, DuplicateMapKey, ElementTopBitSet, EmptyArray, EncodedBlob, EndianArrays, Even,
	Evens, F32be, F32beArrayInlineU8, F32le, F32leArrayInlineU8, F64be, F64beArrayInlineU8,
	F64le, F64leArrayInlineU8, FixedArm, FixedArrays, Flags, FlatItem, FlatSlot,
	FlatSlotDefault, Forward, Gated, Grid, Handle, HandleArraySized, Handled, Holders, HoldersById,
	HoldersIds, HoldersInline, HoldersNamed, I16le, I16leArraySized, I32be,
	I32beArrayInlineU8, I32le, I32leArrayInlineU8, I64le, I8, I8ArraySized, I8ArraySized4,
	InvalidPadding, Keyed, Keyring, KeyringKeysValue, KeyringKeysValueArraySized, Kind,
	Kinded, KindedValue, LeScalars, Leaf, LegacyBlock, LegacyCooldown, LegacyItem,
	LegacySlot, LegacySlotDefault, LengthMismatch, LengthOverflow, Loop, Mapped,
	MissingRequiredField, Named, NamedValue, Nested, NestedArm, NestedArmTagged, NestedDeep,
	NestedDeepInner, NestedElementsValue, NestedElementsValueArraySized2, NestedField,
	OddByte, Optioned, Packed, PackedBlock, PartialMatch, PartialRec, PatternFrame,
	PatternFrameBody, PatternFrameBodyReq, PatternFrameBodyReqExtra,
	PatternFrameBodyReqPayload, PatternFrameBodyResp, PatternFrameBodyRespStatus, PatternMeta,
	PatternMetaReq, Person, PersonDefault, PersonNames, PatternMetaResp, PstringU16be, PstringU8, PstringU8OptionExternal,
	Rebuilt, RebuiltValue, Row, RowCells, SampleBlob, SampleFlags, Scaled, Shade, Shared, SmallU64, Statused,
	StatusedOnly, StatusedStatus, String, Switch, Switched, TagCounted, TagCountedItems,
	TagNamed, TagNamedItems, Tagged, TaggedV, TaggedW, ThrowClosed, ThrowUnknownKind,
	TopBitsValue, TopBitsValueTopBitSetTerminatedArray, Trailing, Tree, TreeArraySized, Twig,
	U16be, U16beArraySized, U16beArraySized3, U16beMapVarintPstringU8, U16beOptionExternal,
	U16beWhen, U16le, U16leArraySized, U16leArraySized129, U16leArraySized3, U16leArraySized4,
	U16leArraySizedArraySized2, U32le, U32leArraySized0, U64be, U64beArrayInlineU8, U64le,
	U64leArrayInlineU8, U8, U8ArraySized, U8ArraySized130, U8ArraySized4, U8Option,
	U8OptionExternal, U8When, U8Wrapped, UnknownKind, Varint, Varu32, Varu64, Void, Widened,
	Window, WindowText, Words,
];

#[test]
#[cfg(target_pointer_width = "64")]
fn sizes_are_those_of_rustc() {
	let schema = include_str!("../lang.pds").to_owned();
	let files = BTreeMap::from([("lang.pds".to_owned(), schema)]);
	let reg = pds2::registry();
	let root = ModuleSpec::File("lang.pds".to_owned());
	let program = parse_program(&root, None, &files, &reg).unwrap();
	let types = mir::from_hir(&program.ns, &reg).unwrap();
	let sizes = size::sizes(&types, &reg, &size::boxed(&types, &reg).unwrap()).unwrap();
	let computed: BTreeMap<String, u64> = sizes
		.iter()
		.map(|(id, size)| {
			let name = types[*id].name.readable_name().to_upper_camel_case();
			(name, *size)
		})
		.collect();
	let wrong: Vec<_> = REAL
		.iter()
		.map(|(name, real)| (*name, *real, computed.get(*name).copied()))
		.filter(|(_, real, computed)| *computed != Some(*real))
		.collect();
	assert!(wrong.is_empty(), "type, real, computed: {wrong:?}");
}
