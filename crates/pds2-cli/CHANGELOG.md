# Changelog

<!-- bureaucrate goes here -->

## [v0.4.6] 2026-12-24

### Dependencies

- Updated `pds2-core` to 0.4.6

## [v0.4.5] 2026-12-24

### Dependencies

- Updated `pds2-core` to 0.4.5

## [v0.4.4] 2026-12-23

### Other changes

- refactor: Operations and typed calls instead of Rust code in the MIR
- refactor: Drop remaining string builders

### Dependencies

- Updated `pds2-core` to 0.4.4

## [v0.4.3] 2026-12-23

### Dependencies

- Updated `pds2-core` to 0.4.3

## [v0.4.2] 2026-12-22

### Added features

#### Codec ir

refactor: use codec ir for lean
refactor: view rust repr
refactor: use codec ir for rust
refactor: struct ir

### Other features

- Errors in pds core

### Other changes

- refactor: Deduplicate logic

### Dependencies

- Updated `pds2-core` to 0.4.2

## [v0.4.1] 2026-12-17

### Dependencies

- Updated `pds2-core` to 0.4.1

## [v0.4.0] 2026-12-17

### Breaking changes

- Repr/codec split

### Added features

- Repr/codec split

### Dependencies

- Updated `pds2-core` to 0.4.0

## [v0.3.5] 2026-12-17

### Dependencies

- Updated `pds2-core` to 0.3.5

## [v0.3.4] 2026-12-16

### Dependencies

- Updated `pds2-core` to 0.3.4

## [v0.3.3] 2026-12-16

### Dependencies

- Updated `pds2-core` to 0.3.3

## [v0.3.2] 2026-12-16

### Dependencies

- Updated `pds2-core` to 0.3.2

## [v0.3.1] 2026-12-09

### Dependencies

- Updated `pds2-core` to 0.3.1

## [v0.3.0] 2026-12-09

### Breaking changes

- Import statement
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

- Import statement
- Namespace specializers and encodings by library
- Specializer functions in libraries, pds2-specializer-bits
- Const statement, expression includes

### Other changes

- refactor: Route specializer lookups through natives
- refactor: Demote test statement to custom def

### Dependencies

- Updated `pds2-core` to 0.3.0

## [v0.2.2] 2026-12-05

### Dependencies

- Updated `pds2-core` to 0.2.2

## [v0.2.1] 2026-11-24

### Added features

- Disable fmt for codegen outut

### Dependencies

- Updated `pds2-core` to 0.2.1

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

### Dependencies

- Updated `pds2-core` to 0.2.0

## [v0.1.1] 2026-11-22

### Other changes

- refactor: Switch to 2024 edition

### Dependencies

- Updated `pds2-core` to 0.1.1
