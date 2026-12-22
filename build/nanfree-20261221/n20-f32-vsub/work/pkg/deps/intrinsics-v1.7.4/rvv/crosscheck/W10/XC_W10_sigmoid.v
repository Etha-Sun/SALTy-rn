(* W10 vsigmoid: formal theorem "same_bits (rvv_lane x) (library chain x) for all x" -- NOT DONE: paused by the supervisor
   (2026-11-10, P-NaN-bits: the end-to-end NaN question is recorded, not pursued).  The empirical result (all 2^32 inputs of the real
   kernel on qemu-riscv64 at VLEN 128/256/512 against the Coq model: 0 unrelated pairs under same_bits) is in work/a1/RESULT.md. *)
From Coq Require Import ZArith.
