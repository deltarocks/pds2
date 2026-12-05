# Changelog

<!-- bureaucrate goes here -->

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
