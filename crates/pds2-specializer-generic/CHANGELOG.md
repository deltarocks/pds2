# Changelog

<!-- bureaucrate goes here -->

## [v0.3.6] 2026-12-24

### Other changes

- refactor: Replace manual codegen with ir

### Dependencies

- Updated `pds-bytes-runtime` to 0.3.6
- Updated `pds2-core` to 0.4.6
- Updated `pds2-specializer-bytes` to 0.3.6

## [v0.3.5] 2026-12-24

### Added features

- Buffers grow by an estimate of the value being written

### Dependencies

- Updated `pds-bytes-runtime` to 0.3.5
- Updated `pds2-core` to 0.4.5
- Updated `pds2-specializer-bytes` to 0.3.5

## [v0.3.4] 2026-12-23

### Bugfixes

- A metadata loop has no more entries than keys

### Dependencies

- Updated `pds-bytes-runtime` to 0.3.4
- Updated `pds2-core` to 0.4.4
- Updated `pds2-specializer-bytes` to 0.3.4

## [v0.3.3] 2026-12-23

### Added features

- Input requirements in default and view
- Values are cast to an asserted type by name

### Dependencies

- Updated `pds-bytes-runtime` to 0.3.3
- Updated `pds2-core` to 0.4.3
- Updated `pds2-specializer-bytes` to 0.3.3

## [v0.3.2] 2026-12-22

### Added features

#### Codec ir

refactor: use codec ir for lean
refactor: view rust repr
refactor: use codec ir for rust
refactor: struct ir

### Other features

- Byte padding natives
- Errors in pds core
- Auto ir

### Other changes

- refactor: Split emitters
- refactor: Deduplicate logic

### Dependencies

- Updated `pds-bytes-runtime` to 0.3.2
- Updated `pds2-core` to 0.4.2
- Updated `pds2-specializer-bytes` to 0.3.2

## [v0.3.1] 2026-12-17

### Added features

- Backed IO

### Dependencies

- Updated `pds2-core` to 0.4.1
- Updated `pds2-specializer-bytes` to 0.3.1

## [v0.3.0] 2026-12-17

### Breaking changes

- Repr/codec split

### Added features

- Repr/codec split

### Dependencies

- Updated `pds2-core` to 0.4.0
- Updated `pds2-specializer-bytes` to 0.3.0

## [v0.2.5] 2026-12-17

### Added features

- Le scalars, fixed arrays

### Dependencies

- Updated `pds2-core` to 0.3.5
- Updated `pds2-specializer-bytes` to 0.2.5

## [v0.2.4] 2026-12-16

### Dependencies

- Updated `pds2-core` to 0.3.4
- Updated `pds2-specializer-bytes` to 0.2.4

## [v0.2.3] 2026-12-16

### Dependencies

- Updated `pds2-core` to 0.3.3
- Updated `pds2-specializer-bytes` to 0.2.3

## [v0.2.2] 2026-12-16

### Dependencies

- Updated `pds2-core` to 0.3.2
- Updated `pds2-specializer-bytes` to 0.2.2

## [v0.2.1] 2026-12-09

### Dependencies

- Updated `pds2-core` to 0.3.1
- Updated `pds2-specializer-bytes` to 0.2.1

## [v0.2.0] 2026-12-09

### Breaking changes

- Import statement
- Wire domains with bits and octets crossings
- Namespace specializers and encodings by library
- Demote test statement to custom def

### Added features

- Import statement
- Wire domains with bits and octets crossings
- Namespace specializers and encodings by library

### Other changes

- refactor: Route specializer lookups through natives
- refactor: Demote test statement to custom def

### Dependencies

- Updated `pds2-core` to 0.3.0
- Updated `pds2-specializer-bytes` to 0.2.0

## [v0.1.4] 2026-12-05

### Dependencies

- Updated `pds2-core` to 0.2.2
- Updated `pds2-specializer-bytes` to 0.1.4

## [v0.1.3] 2026-11-24

### Added features

- Pretty generated code
- Use import type for types

### Dependencies

- Updated `pds2-core` to 0.2.1
- Updated `pds2-specializer-bytes` to 0.1.3

## [v0.1.2] 2026-11-24

### Dependencies

- Updated `pds2-core` to 0.2.0
- Updated `pds2-specializer-bytes` to 0.1.2

## [v0.1.1] 2026-11-22

### Other changes

- refactor: Switch to 2024 edition

### Dependencies

- Updated `pds2-core` to 0.1.1
- Updated `pds2-specializer-bytes` to 0.1.1
