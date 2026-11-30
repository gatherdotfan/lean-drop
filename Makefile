# make            the program: build/lean_drop.so (checks every proof first; needs Lean 4.36: lean-toolchain)
# make test       run it in LiteSVM (Agave's runtime) beside the real Metaplex Core program
# make proofs     what each theorem rests on
# make fixtures   Metaplex Core as it is on mainnet, for the tests (needs the Solana CLI)
# make diff       the compiled program beside the Lean definition, on random instructions (N=3000)
# make onchain PROGRAM=<address> [URL=…]   is that program this commit's build, the one the proofs are about?
LAKE ?= $(shell command -v lake || echo $(HOME)/.elan/bin/lake)
CORE := CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d

build/lean_drop.so: LeanDrop.lean LeanDrop/*.lean lakefile.toml lean-toolchain
	$(LAKE) build
	mkdir -p build
	$(LAKE) exe lean-svm build LeanDrop.Program LeanDrop.entrypoint -o build/lean_drop.so
	shasum -a 256 build/lean_drop.so

tests/fixtures/mpl_core.so:
	mkdir -p tests/fixtures
	solana program dump $(CORE) tests/fixtures/mpl_core.so --url mainnet-beta

fixtures: tests/fixtures/mpl_core.so

test: build/lean_drop.so tests/fixtures/mpl_core.so
	cargo run --release --manifest-path tests/Cargo.toml

proofs:
	$(LAKE) build
	$(LAKE) env lean scripts/Axioms.lean

# The program run as Lean (Model.lean), and the same instructions given to it and to build/lean_drop.so
diff: build/lean_drop.so tests/fixtures/mpl_core.so
	$(LAKE) build drop-model
	cargo run --release --manifest-path tests/Cargo.toml -- diff $(or $(N),3000)

onchain: build/lean_drop.so
	scripts/onchain.sh $(PROGRAM) $(or $(URL),mainnet-beta)

.PHONY: test proofs fixtures diff onchain
