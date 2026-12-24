# Changelog

<!-- bureaucrate goes here -->

## [v0.4.6] 2026-12-24

### Other changes

- refactor: Replace manual codegen with ir
- perf: Packing
- perf: Packed fixed-size codecs
- perf: Reserve less

### Dependencies

- Updated `pds-bits-runtime` to 0.2.10
- Updated `pds-bytes-runtime` to 0.3.6

## [v0.4.5] 2026-12-24

### Added features

- Buffers grow by an estimate of the value being written

### Dependencies

- Updated `pds-bits-runtime` to 0.2.9
- Updated `pds-bytes-runtime` to 0.3.5

## [v0.4.4] 2026-12-23

### Added features

- Sizes of the generated types
- Box large variants of enums in lists
- Upgraded schemas import their numbers
- Prove how much memory a decoder allocates
- Rules convert parts, drop, match tags and send several packets
- Ids in holders and sets have the types of their registries

### Bugfixes

- Declared argument types may be aliases

### Other changes

- perf: String tags are compared without allocating
- refactor: Operations and typed calls instead of Rust code in the MIR
- refactor: Drop remaining string builders

### Dependencies

- Updated `pds-bits-runtime` to 0.2.8
- Updated `pds-bytes-runtime` to 0.3.4

## [v0.4.3] 2026-12-23

### Added features

- Match and comparisons in migration rules
- Migration rules of nominal types
- Computed_field
- Remainder operator, casts of nominal types
- Input requirements in default and view
- Registries and their migration rules
- Contents of registries the server sends
- Output and size requirements in default and view
- Prove that the work of a decoder is linear
- Values are cast to an asserted type by name

### Bugfixes

- Upgrade option to new specializer

### Dependencies

- Updated `pds-bits-runtime` to 0.2.7
- Updated `pds-bytes-runtime` to 0.3.3

## [v0.4.2] 2026-12-22

### Added features

#### Codec ir

refactor: use codec ir for lean
refactor: view rust repr
refactor: use codec ir for rust
refactor: struct ir

### Other features

- Unodirectional pipes
- Comparison operators
- Errors in pds core
- Option(present: $expr)
- Auto ir

### Bugfixes

- An alias with arguments takes them in Rust
- Lean exhausiveness check

### Other changes

- refactor: Drop DataShape in favor of ir
- refactor: Split emitters
- refactor: Deduplicate logic

### Dependencies

- Updated `pds-bits-runtime` to 0.2.6
- Updated `pds-bytes-runtime` to 0.3.2

## [v0.4.1] 2026-12-17

### Added features

- Backed IO

### Dependencies

- Updated `pds-bytes-runtime` to 0.3.1

## [v0.4.0] 2026-12-17

### Breaking changes

- Repr/codec split

### Added features

- Repr/codec split

### Dependencies

- Updated `pds-bytes-runtime` to 0.3.0

## [v0.3.5] 2026-12-17

### Added features

- Le scalars, fixed arrays

### Dependencies

- Updated `pds-bytes-runtime` to 0.2.3

## [v0.3.4] 2026-12-16

### Added features

- Capabilities
- Pattern match

### Other changes

- perf: Inline args

## [v0.3.3] 2026-12-16

### Dependencies

- Updated `pds-bytes-runtime` to 0.2.2

## [v0.3.2] 2026-12-16

### Added features

- Stream and typed errors

### Dependencies

- Updated `pds-bytes-runtime` to 0.2.1

## [v0.3.1] 2026-12-09

### Other changes

- build: Update dependencies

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
- Import statement
- Wire domains with bits and octets crossings
- Namespace specializers and encodings by library
- Specializer functions in libraries, pds2-specializer-bits
- Const statement, expression includes
- Aliases forward use-site arguments, types and bodies

### Bugfixes

- Comptime equality

### Other changes

- refactor: Route specializer lookups through natives
- refactor: BitStr patterns
- refactor: Demote test statement to custom def

### Dependencies

- Updated `pds-bytes-runtime` to 0.2.0

## [v0.2.2] 2026-12-05

### Added features

- Reduce codegen output drifts

## [v0.2.1] 2026-11-24

### Added features

- Disable fmt for codegen outut
- Prettier codegen
- Use import type for types

### Other changes

- build: Update dependencies

## [v0.2.0] 2026-11-24

### Breaking changes

- Packages + deduplication

### Added features

#### Types in module packages

A package written with `--module` may hold types, generated into its module
next to the definition output, which is what a `service` lowers to. Types
outside packages that use them move into the module too, and anything else
using a module package type fails to generate.

### Other features

- Packages + deduplication

## [v0.1.1] 2026-11-22

### Other changes

- refactor: Switch to 2024 edition
