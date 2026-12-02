(* Definitions for the x64 AVX 4x4 transpose unit (E = 8, tile 4 x 4, 64-bit lanes held in 32-bit cells).
   xt_net: the value of register v0_c after the unpack / insertf128 / permute2f128 network, as a function of the four loaded rows.
   xt_lo : the 128-bit register v0_c_lo after the (bh & 2) block (extracted upper half iff the block ran). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From X86Lib Require Import X86Base X86Lib.
Local Open Scope Z_scope.

Definition xt_net (X0 X1 X2 X3 : list Z) (c : Z) : list Z :=
  if c =? 0 then x86_mm256_insertf128_pd (x86_mm256_unpacklo_pd X0 X1) (x86_mm256_castpd256_pd128 (x86_mm256_unpacklo_pd X2 X3)) 1
  else if c =? 1 then x86_mm256_insertf128_pd (x86_mm256_unpackhi_pd X0 X1) (x86_mm256_castpd256_pd128 (x86_mm256_unpackhi_pd X2 X3)) 1
  else if c =? 2 then x86_mm256_permute2f128_pd (x86_mm256_unpacklo_pd X0 X1) (x86_mm256_unpacklo_pd X2 X3) 49
  else x86_mm256_permute2f128_pd (x86_mm256_unpackhi_pd X0 X1) (x86_mm256_unpackhi_pd X2 X3) 49.

Definition xt_lo (X : list Z) (b : Z) : list Z := if b =? 1 then x86_mm256_extractf128_pd X 1 else x86_mm256_castpd256_pd128 X.
