# The image solana-verify builds Lean Drop in, in place of its own Rust images.
#
# solana-verify mounts the repository's contract/ folder in a container of this image and runs
# `cargo fetch` and then `cargo build-sbf` there, and takes the program from target/deploy/. Lean Drop
# is not built by cargo: the `cargo` here is a small script that runs `make` instead, which checks
# every proof and has lean-svm compile the program, and puts the result where solana-verify looks for
# it. Everything the build uses is pinned: the Lean toolchain by contract/lean-toolchain, lean-svm by
# the commit in contract/lakefile.toml, and this base image by its digest.
FROM ubuntu:24.04@sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git make python3 \
 && rm -rf /var/lib/apt/lists/*

# Lean, through elan, at the toolchain the contract names
COPY lean-toolchain /tmp/lean-toolchain
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain "$(cat /tmp/lean-toolchain)" \
 && rm /tmp/lean-toolchain
ENV PATH="/root/.elan/bin:${PATH}"

COPY verify/cargo /usr/local/bin/cargo
COPY verify/rustup /usr/local/bin/rustup
RUN chmod +x /usr/local/bin/cargo /usr/local/bin/rustup

WORKDIR /build
