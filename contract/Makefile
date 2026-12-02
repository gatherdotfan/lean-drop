# make            the program: build/lean_drop.so (checks every proof first; needs Lean 4.36: lean-toolchain)
# make test       run it in LiteSVM (Agave's runtime) beside the real Metaplex Core program
# make proofs     what each theorem rests on, and that it is Lean's three axioms at most
# make audit      that the program keeps to what lean-svm compiles faithfully
# make fixtures   Metaplex Core as it is on mainnet, for the tests
# make features   do the tests run under the runtime features mainnet has on now?
# make diff       the compiled program beside the Lean definition, on random instructions (N=3000)
# make allowlist LIST=wallets.txt [WALLET=<address> | JSON=proofs.json]
#                 a drop's allowlist: its root, one wallet's proof, or every wallet's (scripts/allowlist.py)
# make onchain PROGRAM=<address> [URL=…] [FINAL=1]   is that program this commit's build, the one the proofs
#                 are about, and can it be replaced? (FINAL=1: fail unless it cannot)
LAKE ?= $(shell command -v lake || echo $(HOME)/.elan/bin/lake)

build/lean_drop.so: LeanDrop.lean LeanDrop/*.lean lakefile.toml lean-toolchain
	$(LAKE) build
	mkdir -p build
	$(LAKE) exe lean-svm build LeanDrop.Program LeanDrop.entrypoint -o build/lean_drop.so
	shasum -a 256 build/lean_drop.so
	@echo "$$(python3 scripts/program-hash.py build/lean_drop.so)  as solana-verify and the explorers give it"

tests/fixtures/mpl_core.so:
	mkdir -p tests/fixtures
	python3 scripts/fetch-core.py tests/fixtures/mpl_core.so

fixtures: tests/fixtures/mpl_core.so

features:
	cargo run --release --manifest-path tests/Cargo.toml -- features | python3 scripts/features.py

# A stand-in for Metaplex Core that leaves whatever a test tells it to (LeanDrop/StandIn.lean): for the
# tests of what a claim does when Core has not made the NFT it was asked for. Never deployed.
build/core_stand_in.so: LeanDrop/StandIn.lean lakefile.toml lean-toolchain
	$(LAKE) build LeanDrop.StandIn
	mkdir -p build
	$(LAKE) exe lean-svm build LeanDrop.StandIn LeanDrop.StandIn.entrypoint -o build/core_stand_in.so

# A program that calls the drop's (LeanDrop/Relay.lean): for the test that a claim on a drop of pictures
# refuses to be called by another program. Never deployed.
build/relay.so: LeanDrop/Relay.lean lakefile.toml lean-toolchain
	$(LAKE) build LeanDrop.Relay
	mkdir -p build
	$(LAKE) exe lean-svm build LeanDrop.Relay LeanDrop.Relay.entrypoint -o build/relay.so

test: build/lean_drop.so build/core_stand_in.so build/relay.so tests/fixtures/mpl_core.so
	cargo run --release --manifest-path tests/Cargo.toml

audit:
	python3 scripts/audit.py

proofs:
	$(LAKE) build
	mkdir -p build
	$(LAKE) env lean scripts/Axioms.lean > build/axioms.txt || (cat build/axioms.txt; exit 1)
	cat build/axioms.txt
	python3 scripts/axioms.py build/axioms.txt

# The program run as Lean (Model.lean), and the same instructions given to it and to build/lean_drop.so
diff: build/lean_drop.so build/core_stand_in.so build/relay.so tests/fixtures/mpl_core.so
	$(LAKE) build drop-model
	cargo run --release --manifest-path tests/Cargo.toml -- diff $(or $(N),3000)

allowlist:
	python3 scripts/allowlist.py $(LIST) $(if $(WALLET),--wallet $(WALLET),) $(if $(JSON),--json $(JSON),)

onchain: build/lean_drop.so
	scripts/onchain.sh $(PROGRAM) $(or $(URL),mainnet-beta) $(if $(FINAL),final,)

.PHONY: test proofs audit fixtures features diff onchain allowlist
