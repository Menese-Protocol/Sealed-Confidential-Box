# Sealed Confidential Box

A sealed box for the Internet Computer: a canister holds a secret that no node, node provider or canister can read, and the secret is used only under the canister's own rules.

A secret is stored as a *sealed register*: a class-group (CL_HSM) ciphertext in the canister's state, under one wrapping key that the subnet holds threshold-shared. When canister code allows it, the subnet turns the register into fresh threshold shares for one operation and discards them afterwards. The secret is never reconstructed on any node. The operations are:
- signing under any scheme;
- opening a point;
- decrypting to a recipient;
- resharing to another committee;
- release under conditions.

Properties:
- **No trusted hardware.** The guarantees rest on cryptographic assumptions only.
- **No standing load.** A register costs nothing while idle. One use costs each node about one partial decryption, around 25 ms on a 13-node subnet. Proofs that identify a faulty node run only when a combined result fails its check.
- **Modelled on the IC's threshold machinery.** Key generation, dealing and resharing follow the subnet's existing threshold keys.

The design and its security basis are in [`docs/SPEC.md`](docs/SPEC.md). The formal results are in [`lean/VERIFICATION.md`](lean/VERIFICATION.md).

## Repository layout

| Path | Contents |
|---|---|
| `crates/tsr-core` | Dependency-free fixed-width GCD core, and its Lean proofs on the extracted Rust source (`proofs/lean`). |
| `crates/tsr-cl` | Class groups (NUCOMP/NUDUPL), CL encryption, setup, DKG and resharing, threshold decryption, sealed registers, and the robust engine (optimistic unseal with dealer consistency proofs, blame, bound one-use presignatures, owner-bound import). |
| `crates/tsr-chains` | Chain programs: Monero CLSAG, Zcash Orchard, ECDSA, encrypted data, each checked with the chain's own reference code. |
| `crates/tsr-fcmp` | Threshold FCMP++ spend authorization (SA+L), checked with the verifier of the FCMP++ reference implementation. |
| `crates/tsr-canister` | Coordinator canister: stores registers and checks every node contribution on-chain. |
| `crates/tsr-pic` | End-to-end runs on DFINITY replica code: PocketIC (an NNS subnet plus a 13-node application subnet), and a local replica process over the public HTTP interface. |
| `lean/` | Lean 4 + Mathlib development, `VERIFICATION.md` (theorem index) and `verify.sh`. |
| `docs/SPEC.md` | Protocol specification, security properties, measured costs, scope and open questions. |

## Building and checking

Requirements: a recent stable Rust with the `wasm32-unknown-unknown` target; `elan` for Lean; `cargo-hax` for the extraction check; `pocket-ic-server` 13.x for the PocketIC run.

```
# Lean development, Rust/Lean differential test, certificates, and the extracted-code proofs
cd lean && ./verify.sh

# Rust
(cd crates/tsr-core && cargo test --release)
(cd crates/tsr-cl && cargo test --release)
(cd crates/tsr-chains && cargo test --release)
(cd crates/tsr-fcmp && cargo test --release)

# protocol runs (a 13-node subnet simulated in one process)
(cd crates/tsr-cl && cargo run --release --example unseal_prototype)
(cd crates/tsr-cl && N=13 EPOCHS=3 MASKS=1 cargo run --release --example dkg_prototype)
(cd crates/tsr-chains && cargo run --release --example robust_demo)

# on DFINITY replica code
(cd crates/tsr-canister && cargo build --release --target wasm32-unknown-unknown)
(cd crates/tsr-pic && POCKET_IC_BIN=/path/to/pocket-ic-server cargo test --release)
# REPLICA_URL: a local replica, for example the one `dfx start` runs (dfx 0.26 or later)
(cd crates/tsr-pic && REPLICA_URL=http://127.0.0.1:<port> cargo run --release --example real_replica)
```

## Status

This is a research implementation. Its known limitations are listed in [`docs/SPEC.md` §5](docs/SPEC.md#5-scope-and-limitations); in particular, the node-side protocol runs beside the replica rather than inside it, and the work has not been independently reviewed.

## Credits

Developed by the **Menese DeFi Team** as a contribution to Internet Computer protocol development.

This work builds on:
- the Castagnos–Laguillaumie encryption scheme and its threshold variants;
- the IC's threshold ECDSA, Schnorr and vetKeys designs;
- the FCMP++ reference implementation;
- `hax` and Aeneas for Rust-to-Lean extraction;
- Mathlib.

## Licence

Apache License, Version 2.0. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
