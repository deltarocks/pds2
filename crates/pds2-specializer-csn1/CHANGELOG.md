# Changelog

<!-- bureaucrate goes here -->

## [v0.3.6] 2026-12-24

### Other changes

- refactor: Replace manual codegen with ir

### Dependencies

- Updated `pds-bits-runtime` to 0.2.10
- Updated `pds-bytes-runtime` to 0.3.6
- Updated `pds2-core` to 0.4.6
- Updated `pds2-specializer-bits` to 0.2.6
- Updated `pds2-specializer-bytes` to 0.3.6
- Updated `pds2-specializer-protodef` to 0.3.6

## [v0.3.5] 2026-12-24

### Dependencies

- Updated `pds-bits-runtime` to 0.2.9
- Updated `pds-bytes-runtime` to 0.3.5
- Updated `pds2-core` to 0.4.5
- Updated `pds2-specializer-bits` to 0.2.5
- Updated `pds2-specializer-bytes` to 0.3.5
- Updated `pds2-specializer-protodef` to 0.3.5

## [v0.3.4] 2026-12-23

### Dependencies

- Updated `pds-bits-runtime` to 0.2.8
- Updated `pds-bytes-runtime` to 0.3.4
- Updated `pds2-core` to 0.4.4
- Updated `pds2-specializer-bits` to 0.2.4
- Updated `pds2-specializer-bytes` to 0.3.4
- Updated `pds2-specializer-protodef` to 0.3.4

## [v0.3.3] 2026-12-23

### Added features

- Computed_field

### Dependencies

- Updated `pds-bits-runtime` to 0.2.7
- Updated `pds-bytes-runtime` to 0.3.3
- Updated `pds2-core` to 0.4.3
- Updated `pds2-specializer-bits` to 0.2.3
- Updated `pds2-specializer-bytes` to 0.3.3
- Updated `pds2-specializer-protodef` to 0.3.3

## [v0.3.2] 2026-12-22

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

- refactor: Split emitters
- refactor: Deduplicate logic

### Dependencies

- Updated `pds-bits-runtime` to 0.2.6
- Updated `pds-bytes-runtime` to 0.3.2
- Updated `pds2-core` to 0.4.2
- Updated `pds2-specializer-bits` to 0.2.2
- Updated `pds2-specializer-bytes` to 0.3.2
- Updated `pds2-specializer-protodef` to 0.3.2

## [v0.3.1] 2026-12-17

### Added features

- Backed IO

### Dependencies

- Updated `pds-bits-runtime` to 0.2.5
- Updated `pds-bytes-runtime` to 0.3.1
- Updated `pds2-core` to 0.4.1
- Updated `pds2-specializer-bits` to 0.2.1
- Updated `pds2-specializer-bytes` to 0.3.1
- Updated `pds2-specializer-protodef` to 0.3.1

## [v0.3.0] 2026-12-17

### Breaking changes

- Repr/codec split

### Added features

- Repr/codec split

### Dependencies

- Updated `pds-bits-runtime` to 0.2.4
- Updated `pds-bytes-runtime` to 0.3.0
- Updated `pds2-core` to 0.4.0
- Updated `pds2-specializer-bits` to 0.2.0
- Updated `pds2-specializer-bytes` to 0.3.0
- Updated `pds2-specializer-protodef` to 0.3.0

## [v0.2.5] 2026-12-17

### Added features

- Le scalars, fixed arrays

### Dependencies

- Updated `pds-bits-runtime` to 0.2.3
- Updated `pds-bytes-runtime` to 0.2.3
- Updated `pds2-core` to 0.3.5
- Updated `pds2-specializer-bits` to 0.1.5
- Updated `pds2-specializer-bytes` to 0.2.5
- Updated `pds2-specializer-protodef` to 0.2.5

## [v0.2.4] 2026-12-16

### Added features

- Bits runtime
- Pattern match

### Other changes

- perf: Inline args

### Dependencies

- Updated `pds2-core` to 0.3.4
- Updated `pds2-specializer-bits` to 0.1.4
- Updated `pds2-specializer-bytes` to 0.2.4
- Updated `pds2-specializer-protodef` to 0.2.4

## [v0.2.3] 2026-12-16

### Dependencies

- Updated `pds-bits-runtime` to 0.2.2
- Updated `pds-bytes-runtime` to 0.2.2
- Updated `pds2-core` to 0.3.3
- Updated `pds2-specializer-bits` to 0.1.3
- Updated `pds2-specializer-bytes` to 0.2.3
- Updated `pds2-specializer-protodef` to 0.2.3

## [v0.2.2] 2026-12-16

### Dependencies

- Updated `pds-bits-runtime` to 0.2.1
- Updated `pds-bytes-runtime` to 0.2.1
- Updated `pds2-core` to 0.3.2
- Updated `pds2-specializer-bits` to 0.1.2
- Updated `pds2-specializer-bytes` to 0.2.2
- Updated `pds2-specializer-protodef` to 0.2.2

## [v0.2.1] 2026-12-09

### Dependencies

- Updated `pds2-core` to 0.3.1
- Updated `pds2-specializer-bits` to 0.1.1
- Updated `pds2-specializer-bytes` to 0.2.1
- Updated `pds2-specializer-protodef` to 0.2.1

## [v0.2.0] 2026-12-09

### Breaking changes

- Import statement
- Wire domains with bits and octets crossings
- Namespace specializers and encodings by library
- Specializer functions in libraries, pds2-specializer-bits

### Added features

- Bitstrings
- Import statement
- Wire domains with bits and octets crossings
- Namespace specializers and encodings by library
- Specializer functions in libraries, pds2-specializer-bits

### Other changes

- refactor: Route specializer lookups through natives
- refactor: BitStr patterns

### Dependencies

- Updated `pds-bits-runtime` to 0.2.0
- Updated `pds-bytes-runtime` to 0.2.0
- Updated `pds2-core` to 0.3.0
- Updated `pds2-specializer-bits` to 0.1.0
- Updated `pds2-specializer-bytes` to 0.2.0
- Updated `pds2-specializer-protodef` to 0.2.0

## [v0.1.4] 2026-12-05

### Dependencies

- Updated `pds2-core` to 0.2.2
- Updated `pds2-specializer-protodef` to 0.1.4

## [v0.1.3] 2026-11-24

### Added features

- Pretty generated code

### Dependencies

- Updated `pds2-core` to 0.2.1
- Updated `pds2-specializer-protodef` to 0.1.3

## [v0.1.2] 2026-11-24

### Dependencies

- Updated `pds2-core` to 0.2.0
- Updated `pds2-specializer-protodef` to 0.1.2

## [v0.1.1] 2026-11-22

### Other changes

- refactor: Switch to 2024 edition

### Dependencies

- Updated `pds-bits-runtime` to 0.1.1
- Updated `pds2-core` to 0.1.1
- Updated `pds2-specializer-protodef` to 0.1.1
