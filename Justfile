protoc := "nix shell nixpkgs#protobuf -c protoc"

bifrostlink-gen:
	rm -rf target/bifrostlink-gen
	mkdir -p target/bifrostlink-gen
	echo 'edition = "2024"' > target/bifrostlink-gen/rustfmt.toml
	cargo run compile crates/pds2-specializer-bifrostlink/tests/remowt.pds rust --to target/bifrostlink-gen
	rustfmt --check target/bifrostlink-gen/mod.rs

descriptor-set:
	mkdir -p target
	{{protoc}} -I crates/protobuf-descriptor --include_imports --descriptor_set_out=target/descriptor.pb google/protobuf/descriptor.proto

descriptor: descriptor-set
	cargo run protobuf convert target/descriptor.pb --root google/protobuf/descriptor.proto --to crates/protobuf-descriptor/descriptor.pds

descriptor-check: descriptor-set
	cargo run protobuf convert target/descriptor.pb --root google/protobuf/descriptor.proto --to target/descriptor.check.pds
	diff crates/protobuf-descriptor/descriptor.pds target/descriptor.check.pds

test: bifrostlink-gen descriptor-check
	cargo test --workspace
	cd ts && deno test --allow-net --allow-read

runtime-errors:
	rm -rf target/runtime-errors
	cargo run compile crates/pds-bytes-runtime/errors.pds rust --to target/runtime-errors/rust
	cargo run compile crates/pds-bytes-runtime/errors.pds import-library --to target/runtime-errors/import
	cargo run compile crates/pds-bytes-runtime/errors.pds typescript --to target/runtime-errors/ts
	rm -rf crates/pds-bytes-runtime/src/errors ts/pds-bytes-runtime/errors
	mv target/runtime-errors/rust crates/pds-bytes-runtime/src/errors
	mv target/runtime-errors/ts ts/pds-bytes-runtime/errors
	cp target/runtime-errors/import/import.pds crates/pds-bytes-runtime/errors.import.pds
