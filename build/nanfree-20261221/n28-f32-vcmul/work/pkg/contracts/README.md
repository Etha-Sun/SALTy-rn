# Contract provenance

The sole intrinsic provider is the read-only repository dependency
`build/e2e3-workers-20261106/intrinsics-v1.7.4`.
`ledger.json` pins its `MANIFEST-v174.json` and `SHA256SUMS-v174`.
The checker verifies every published checksum before generating proof units.

NEON units include `neon/neon_contracts.h`; RVV units contain the exact
`rvv/rvv_contracts_vlen{128,256,512}.h` text. Parser-only declarations used by
the lowering tool do not provide proof contracts. Generated copy helpers are
bodyless shared-library calls in QCP, and their generated native bodies are
executed by the differential harness.

`proof/audit_contracts.py` preprocesses the authoritative headers and compares
each live provider declaration/specification byte for byte. Require and Ensure
mutations are passed through the same comparison and must be rejected.
