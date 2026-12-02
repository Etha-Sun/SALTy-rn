# Original Bopt partial proof recipes

These checked source VC recipes belong to the frozen original Bopt, whose reference postcondition is known false. They are reusable partial evidence, never a complete VC_Correct or a repair proof. No .vo is copied. status.json records every copied source hash and its original compilation record.

The archived generated goals have 282 fields per profile. Replaying these recipes needs the pinned QCP/Coq flags, freshly compiled package mathematics, C17Initial.InitialFacts, each profile's StructLayout and the listed StructBridge namespace. Generate a new original source interface through rvv_qcp.run(..., source_file=PKG/'proof/lowered-rvv/x32-packw-gemm-goi.Bopt-rvv.lowered.c') before granting new source-run credit. The generator and immutable original are included in this package. This directory is an archive of checked recipes, not a self-contained successful gate.

The repaired source cannot yet generate a full interface: the shared strided-store contract requires initialized contiguous storage, while its output domain includes uninitialized untouched gaps. See evidence/REQUEST-INTRINSIC.md. Do not strengthen the output precondition or invent an intrinsic contract to bypass that issue.
