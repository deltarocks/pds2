{
  description = "Prodocol Description Something 2";
  inputs = {
    nixpkgs.url = "github:nixos/nixpkgs/release-26.11";
    flake-parts = {
      url = "github:hercules-ci/flake-parts";
      inputs.nixpkgs-lib.follows = "nixpkgs";
    };
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    crane.url = "github:ipetkov/crane";
    shelly.url = "github:CertainLach/shelly";
  };
  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      imports = [ inputs.shelly.flakeModule ];
      systems = inputs.nixpkgs.lib.systems.flakeExposed;
      perSystem =
        {
          system,
          pkgs,
          lib,
          ...
        }:
        let
          rust = pkgs.rust-bin.fromRustupToolchainFile ./rust-toolchain.toml;
          craneLib = (inputs.crane.mkLib pkgs).overrideToolchain rust;
        in
        {
          _module.args.pkgs = import inputs.nixpkgs {
            inherit system;
            overlays = [ inputs.rust-overlay.overlays.default ];
          };
          packages =
            let
              pds2 = craneLib.buildPackage {
                inherit (craneLib.crateNameFromCargoToml { cargoToml = ./crates/pds2/Cargo.toml; })
                  pname
                  version
                  ;
                src = lib.cleanSourceWith {
                  src = ./.;
                  filter =
                    path: type:
                    craneLib.filterCargoSources path type
                    || lib.any (ext: lib.hasSuffix ext path) [
                      ".pds"
                      ".lean"
                      ".der"
                      ".snap"
                    ];
                  name = "source";
                };
                strictDeps = true;
                meta.mainProgram = "pds2";
              };
            in
            {
              inherit pds2;
              default = pds2;
            };
          shelly.shells.default = {
            factory = craneLib.devShell;
            packages = with pkgs; [
              tree-sitter
              nodejs
              binutils
              cargo-edit
              pkg-config
              lean4
            ];
            buildInputs = with pkgs; [ openssl ];
          };
        };
    };
}
