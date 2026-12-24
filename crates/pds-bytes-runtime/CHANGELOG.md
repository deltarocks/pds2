# Changelog

<!-- bureaucrate goes here -->

## [v0.3.6] 2026-12-24

### Other changes

- refactor: Replace manual codegen with ir
- perf: Packing
- perf: Packed fixed-size codecs
- perf: Reserve less

## [v0.3.5] 2026-12-24

### Added features

- Arrays of numbers are written at once
- Buffers grow by an estimate of the value being written

## [v0.3.4] 2026-12-23

### Bugfixes

- Nested lists do not allocate for the same input twice

## [v0.3.3] 2026-12-23

### Added features

- Input requirements in default and view
- Output and size requirements in default and view
- Natives for chunk data

## [v0.3.2] 2026-12-22

### Added features

- Errors in pds core

### Other changes

- refactor: Deduplicate logic

## [v0.3.1] 2026-12-17

### Added features

- Backed IO

## [v0.3.0] 2026-12-17

### Breaking changes

- Repr/codec split

### Added features

- Repr/codec split

## [v0.2.3] 2026-12-17

### Added features

- Le scalars, fixed arrays

## [v0.2.2] 2026-12-16

### Added features

- Nested streams

### Other changes

- perf: Reduce overhead of buffer serialization

## [v0.2.1] 2026-12-16

### Added features

- Asn1 time types

## [v0.2.0] 2026-12-09

### Breaking changes

- Wire domains with bits and octets crossings

### Added features

- Asn1 specializer with BER and DER
- Wire domains with bits and octets crossings
- Oid and RelativeOid for ASN1

### Other changes

- refactor: BitStr patterns

## [v0.1.3] 2026-11-22

### Other changes

- refactor: Switch to 2024 edition
