# Changelog

<!-- bureaucrate goes here -->

## [v0.5.1] 2026-12-24

### Other changes

- refactor: Replace manual codegen with ir
- perf: Packing
- perf: Packed fixed-size codecs

### Dependencies

- Updated `pds2-cli` to 0.4.6
- Updated `pds2-core` to 0.4.6
- Updated `pds2-specializer-asn1` to 0.2.6
- Updated `pds2-specializer-bits` to 0.2.6
- Updated `pds2-specializer-bytes` to 0.3.6
- Updated `pds2-specializer-csn1` to 0.3.6
- Updated `pds2-specializer-generic` to 0.3.6
- Updated `pds2-specializer-protobuf` to 0.3.6
- Updated `pds2-specializer-protodef` to 0.3.6
- Updated `protobuf-descriptor` to 0.3.6

## [v0.5.0] 2026-12-24

### Breaking changes

- Move minecraft-data out
- Move the bifrostlink specializer out

### Added features

- Buffers grow by an estimate of the value being written

### Other changes

- refactor: Move minecraft-data out
- refactor: Move the bifrostlink specializer out

### Dependencies

- Updated `pds2-cli` to 0.4.5
- Updated `pds2-core` to 0.4.5
- Updated `pds2-specializer-asn1` to 0.2.5
- Updated `pds2-specializer-bits` to 0.2.5
- Updated `pds2-specializer-bytes` to 0.3.5
- Updated `pds2-specializer-csn1` to 0.3.5
- Updated `pds2-specializer-generic` to 0.3.5
- Updated `pds2-specializer-protobuf` to 0.3.5
- Updated `pds2-specializer-protodef` to 0.3.5
- Updated `protobuf-descriptor` to 0.3.5

## [v0.4.4] 2026-12-23

### Added features

- Sizes of the generated types
- Box large variants of enums in lists
- Upgraded schemas import their numbers
- Prove how much memory a decoder allocates
- Ids in holders and sets have the types of their registries

### Bugfixes

- Nested lists do not allocate for the same input twice
- A metadata loop has no more entries than keys
- Declared argument types may be aliases

### Other changes

- perf: String tags are compared without allocating
- refactor: Drop remaining string builders
- refactor: Drop generated code

### Dependencies

- Updated `pds2-cli` to 0.4.4
- Updated `pds2-core` to 0.4.4
- Updated `pds2-specializer-asn1` to 0.2.4
- Updated `pds2-specializer-bifrostlink` to 0.3.4
- Updated `pds2-specializer-bits` to 0.2.4
- Updated `pds2-specializer-bytes` to 0.3.4
- Updated `pds2-specializer-csn1` to 0.3.4
- Updated `pds2-specializer-generic` to 0.3.4
- Updated `pds2-specializer-minecraft-data` to 0.4.4
- Updated `pds2-specializer-protobuf` to 0.3.4
- Updated `pds2-specializer-protodef` to 0.3.4
- Updated `protobuf-descriptor` to 0.3.4

## [v0.4.3] 2026-12-23

### Added features

- Name the id fields of upgraded schemas
- Computed_field
- Join split fields of upgraded schemas
- Input requirements in default and view
- Output and size requirements in default and view
- Prove that the work of a decoder is linear

### Bugfixes

- Upgrade option to new specializer

### Dependencies

- Updated `pds2-cli` to 0.4.3
- Updated `pds2-core` to 0.4.3
- Updated `pds2-specializer-asn1` to 0.2.3
- Updated `pds2-specializer-bifrostlink` to 0.3.3
- Updated `pds2-specializer-bits` to 0.2.3
- Updated `pds2-specializer-bytes` to 0.3.3
- Updated `pds2-specializer-csn1` to 0.3.3
- Updated `pds2-specializer-generic` to 0.3.3
- Updated `pds2-specializer-minecraft-data` to 0.4.3
- Updated `pds2-specializer-protobuf` to 0.3.3
- Updated `pds2-specializer-protodef` to 0.3.3
- Updated `protobuf-descriptor` to 0.3.3

## [v0.4.2] 2026-12-22

### Added features

#### Codec ir

refactor: use codec ir for lean
refactor: view rust repr
refactor: use codec ir for rust
refactor: struct ir

### Other features

- Errors in pds core
- Auto ir

### Other changes

- refactor: Drop DataShape in favor of ir
- refactor: Deduplicate logic

### Dependencies

- Updated `pds2-cli` to 0.4.2
- Updated `pds2-core` to 0.4.2
- Updated `pds2-specializer-asn1` to 0.2.2
- Updated `pds2-specializer-bifrostlink` to 0.3.2
- Updated `pds2-specializer-bits` to 0.2.2
- Updated `pds2-specializer-bytes` to 0.3.2
- Updated `pds2-specializer-csn1` to 0.3.2
- Updated `pds2-specializer-generic` to 0.3.2
- Updated `pds2-specializer-minecraft-data` to 0.4.2
- Updated `pds2-specializer-protobuf` to 0.3.2
- Updated `pds2-specializer-protodef` to 0.3.2
- Updated `protobuf-descriptor` to 0.3.2

## [v0.4.1] 2026-12-17

### Added features

- Backed IO

### Dependencies

- Updated `pds2-cli` to 0.4.1
- Updated `pds2-core` to 0.4.1
- Updated `pds2-specializer-asn1` to 0.2.1
- Updated `pds2-specializer-bifrostlink` to 0.3.1
- Updated `pds2-specializer-bits` to 0.2.1
- Updated `pds2-specializer-bytes` to 0.3.1
- Updated `pds2-specializer-csn1` to 0.3.1
- Updated `pds2-specializer-generic` to 0.3.1
- Updated `pds2-specializer-minecraft-data` to 0.4.1
- Updated `pds2-specializer-protobuf` to 0.3.1
- Updated `pds2-specializer-protodef` to 0.3.1
- Updated `protobuf-descriptor` to 0.3.1

## [v0.4.0] 2026-12-17

### Breaking changes

- Repr/codec split

### Added features

- Repr/codec split

### Dependencies

- Updated `pds2-cli` to 0.4.0
- Updated `pds2-core` to 0.4.0
- Updated `pds2-specializer-asn1` to 0.2.0
- Updated `pds2-specializer-bifrostlink` to 0.3.0
- Updated `pds2-specializer-bits` to 0.2.0
- Updated `pds2-specializer-bytes` to 0.3.0
- Updated `pds2-specializer-csn1` to 0.3.0
- Updated `pds2-specializer-generic` to 0.3.0
- Updated `pds2-specializer-minecraft-data` to 0.4.0
- Updated `pds2-specializer-protobuf` to 0.3.0
- Updated `pds2-specializer-protodef` to 0.3.0
- Updated `protobuf-descriptor` to 0.3.0

## [v0.3.5] 2026-12-17

### Added features

- Le scalars, fixed arrays

### Dependencies

- Updated `pds2-cli` to 0.3.5
- Updated `pds2-core` to 0.3.5
- Updated `pds2-specializer-asn1` to 0.1.5
- Updated `pds2-specializer-bifrostlink` to 0.2.5
- Updated `pds2-specializer-bits` to 0.1.5
- Updated `pds2-specializer-bytes` to 0.2.5
- Updated `pds2-specializer-csn1` to 0.2.5
- Updated `pds2-specializer-generic` to 0.2.5
- Updated `pds2-specializer-minecraft-data` to 0.3.5
- Updated `pds2-specializer-protobuf` to 0.2.5
- Updated `pds2-specializer-protodef` to 0.2.5
- Updated `protobuf-descriptor` to 0.2.3

## [v0.3.4] 2026-12-16

### Added features

- Pattern match

### Dependencies

- Updated `pds2-cli` to 0.3.4
- Updated `pds2-core` to 0.3.4
- Updated `pds2-specializer-asn1` to 0.1.4
- Updated `pds2-specializer-bifrostlink` to 0.2.4
- Updated `pds2-specializer-bits` to 0.1.4
- Updated `pds2-specializer-bytes` to 0.2.4
- Updated `pds2-specializer-csn1` to 0.2.4
- Updated `pds2-specializer-generic` to 0.2.4
- Updated `pds2-specializer-minecraft-data` to 0.3.4
- Updated `pds2-specializer-protobuf` to 0.2.4
- Updated `pds2-specializer-protodef` to 0.2.4

## [v0.3.3] 2026-12-16

### Dependencies

- Updated `pds2-cli` to 0.3.3
- Updated `pds2-core` to 0.3.3
- Updated `pds2-specializer-asn1` to 0.1.3
- Updated `pds2-specializer-bifrostlink` to 0.2.3
- Updated `pds2-specializer-bits` to 0.1.3
- Updated `pds2-specializer-bytes` to 0.2.3
- Updated `pds2-specializer-csn1` to 0.2.3
- Updated `pds2-specializer-generic` to 0.2.3
- Updated `pds2-specializer-minecraft-data` to 0.3.3
- Updated `pds2-specializer-protobuf` to 0.2.3
- Updated `pds2-specializer-protodef` to 0.2.3
- Updated `protobuf-descriptor` to 0.2.2

## [v0.3.2] 2026-12-16

### Added features

- Asn1 time types

### Dependencies

- Updated `pds2-cli` to 0.3.2
- Updated `pds2-core` to 0.3.2
- Updated `pds2-specializer-asn1` to 0.1.2
- Updated `pds2-specializer-bifrostlink` to 0.2.2
- Updated `pds2-specializer-bits` to 0.1.2
- Updated `pds2-specializer-bytes` to 0.2.2
- Updated `pds2-specializer-csn1` to 0.2.2
- Updated `pds2-specializer-generic` to 0.2.2
- Updated `pds2-specializer-minecraft-data` to 0.3.2
- Updated `pds2-specializer-protobuf` to 0.2.2
- Updated `pds2-specializer-protodef` to 0.2.2
- Updated `protobuf-descriptor` to 0.2.1

## [v0.3.1] 2026-12-09

### Dependencies

- Updated `pds2-cli` to 0.3.1
- Updated `pds2-core` to 0.3.1
- Updated `pds2-specializer-asn1` to 0.1.1
- Updated `pds2-specializer-bifrostlink` to 0.2.1
- Updated `pds2-specializer-bits` to 0.1.1
- Updated `pds2-specializer-bytes` to 0.2.1
- Updated `pds2-specializer-csn1` to 0.2.1
- Updated `pds2-specializer-generic` to 0.2.1
- Updated `pds2-specializer-minecraft-data` to 0.3.1
- Updated `pds2-specializer-protobuf` to 0.2.1
- Updated `pds2-specializer-protodef` to 0.2.1

## [v0.3.0] 2026-12-09

### Breaking changes

- Import statement
- Wire domains with bits and octets crossings
- Namespace specializers and encodings by library
- Specializer functions in libraries, pds2-specializer-bits
- Test statement checked at compile time and generated as tests
- Demote test statement to custom def

### Added features

#### Test statement checked at compile time and generated as tests

Change-Id: Ie17ebf7d0ab38203af372bb5021a59336a6a6964
Signed-off-by: Yaroslav Bolyukin <iam@lach.pw>

feat: test expectations for failing codecs, @std/assert in TypeScript tests

### Other features

- Bitstrings
- Asn1 specializer with BER and DER
- Import statement
- Wire domains with bits and octets crossings
- Namespace specializers and encodings by library
- Specializer functions in libraries, pds2-specializer-bits
- Oid and RelativeOid for ASN1
- Const statement, expression includes
- Aliases forward use-site arguments, types and bodies

### Other changes

- refactor: BitStr patterns
- refactor: Demote test statement to custom def

### Dependencies

- Updated `pds2-cli` to 0.3.0
- Updated `pds2-core` to 0.3.0
- Updated `pds2-specializer-asn1` to 0.1.0
- Updated `pds2-specializer-bifrostlink` to 0.2.0
- Updated `pds2-specializer-bits` to 0.1.0
- Updated `pds2-specializer-bytes` to 0.2.0
- Updated `pds2-specializer-csn1` to 0.2.0
- Updated `pds2-specializer-generic` to 0.2.0
- Updated `pds2-specializer-minecraft-data` to 0.3.0
- Updated `pds2-specializer-protobuf` to 0.2.0
- Updated `pds2-specializer-protodef` to 0.2.0
- Updated `protobuf-descriptor` to 0.2.0

## [v0.2.2] 2026-12-05

### Dependencies

- Updated `pds2-cli` to 0.2.2
- Updated `pds2-core` to 0.2.2
- Updated `pds2-specializer-bifrostlink` to 0.1.4
- Updated `pds2-specializer-bytes` to 0.1.4
- Updated `pds2-specializer-csn1` to 0.1.4
- Updated `pds2-specializer-generic` to 0.1.4
- Updated `pds2-specializer-minecraft-data` to 0.2.2
- Updated `pds2-specializer-protobuf` to 0.1.4
- Updated `pds2-specializer-protodef` to 0.1.4

## [v0.2.1] 2026-11-24

### Dependencies

- Updated `pds2-cli` to 0.2.1
- Updated `pds2-core` to 0.2.1
- Updated `pds2-specializer-bifrostlink` to 0.1.3
- Updated `pds2-specializer-bytes` to 0.1.3
- Updated `pds2-specializer-csn1` to 0.1.3
- Updated `pds2-specializer-generic` to 0.1.3
- Updated `pds2-specializer-minecraft-data` to 0.2.1
- Updated `pds2-specializer-protobuf` to 0.1.3
- Updated `pds2-specializer-protodef` to 0.1.3
- Updated `protobuf-descriptor` to 0.1.2

## [v0.2.0] 2026-11-24

### Breaking changes

- Packages + deduplication

### Added features

- Packages + deduplication

### Bugfixes

- Survey hashes ignore named argument order
- Merge hashes reference cycles as a whole

  A definition on a cycle kept an alias to an older version when another member of the cycle changed, because its hash was memoized while the cycle was still being walked.

### Dependencies

- Updated `pds2-cli` to 0.2.0
- Updated `pds2-core` to 0.2.0
- Updated `pds2-specializer-bifrostlink` to 0.1.2
- Updated `pds2-specializer-bytes` to 0.1.2
- Updated `pds2-specializer-csn1` to 0.1.2
- Updated `pds2-specializer-generic` to 0.1.2
- Updated `pds2-specializer-minecraft-data` to 0.2.0
- Updated `pds2-specializer-protobuf` to 0.1.2
- Updated `pds2-specializer-protodef` to 0.1.2

## [v0.1.1] 2026-11-22

### Other changes

- refactor: Switch to 2024 edition

### Dependencies

- Updated `pds2-cli` to 0.1.1
- Updated `pds2-core` to 0.1.1
- Updated `pds2-specializer-bifrostlink` to 0.1.1
- Updated `pds2-specializer-bytes` to 0.1.1
- Updated `pds2-specializer-csn1` to 0.1.1
- Updated `pds2-specializer-generic` to 0.1.1
- Updated `pds2-specializer-minecraft-data` to 0.1.1
- Updated `pds2-specializer-protobuf` to 0.1.1
- Updated `pds2-specializer-protodef` to 0.1.1
- Updated `protobuf-descriptor` to 0.1.1
