protoc := "nix shell nixpkgs#protobuf -c protoc"

lang:
	rm -rf crates/lang-tests/src/generated ts/lang-tests/generated
	cargo run compile crates/lang-tests/lang.pds rust --to crates/lang-tests/src/generated
	cargo run compile crates/lang-tests/lang.pds typescript --to ts/lang-tests/generated

csn1:
	rm -rf crates/csn1-tests/src/generated
	cargo run compile crates/csn1-tests/csn1.pds rust --to crates/csn1-tests/src/generated

asn1:
	rm -rf crates/asn1-tests/src/generated
	cargo run compile crates/asn1-tests/asn1.pds rust --to crates/asn1-tests/src/generated

mixed:
	rm -rf crates/mixed-tests/src/generated
	cargo run compile crates/mixed-tests/mixed.pds rust --to crates/mixed-tests/src/generated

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
	just descriptor-gen crates/protobuf-descriptor/descriptor.pds

bootstrap:
	just descriptor-gen crates/protobuf-descriptor/bootstrap.pds
	just descriptor

descriptor-gen schema:
	rm -rf target/descriptor-gen
	cargo run compile {{schema}} rust --to target/descriptor-gen
	rm -rf crates/protobuf-descriptor/src/generated
	mv target/descriptor-gen crates/protobuf-descriptor/src/generated

descriptor-check: descriptor-set
	cargo run protobuf convert target/descriptor.pb --root google/protobuf/descriptor.proto --to target/descriptor.check.pds
	diff crates/protobuf-descriptor/descriptor.pds target/descriptor.check.pds

test: lang csn1 asn1 mixed bifrostlink-gen descriptor-check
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
