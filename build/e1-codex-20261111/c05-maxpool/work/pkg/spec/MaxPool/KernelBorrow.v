(* Byte-address windows; definitions retain all input and output frames. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Export MixedInput MemoryWindows OutputWindows KernelState.
From VektoRvv Require Import RvvModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition mp_read_values F p n := mp_values_n F p (Z.to_nat n).
Definition mp_read_rest F p n := mp_data (mp_fpop_window F p (Z.to_nat n)).
Definition mp_write_rest W O p n := mp_out (mp_addr_pop_window W p (Z.to_nat n)) O.
Definition mp_neon_pass_vector F PT table offset K group done lo hi : list Z :=
 vgen 4(fun j=>bits32(mp_after_groups F PT table offset K group (done+j) lo hi)).
Definition mp_rvv_row_cursor PT table offset row channel :=
 mp_u64(mp_ptr_get PT(table+8*row)+offset)+4*channel.
Lemma mp_read_view : forall F p n,
 0<=n ->mp_window F p n ->mp_data F --||--
 FloatArray.full p n (mp_read_values F p n)**mp_read_rest F p n.
Proof.
 intros F p n Hn Hwin;unfold mp_read_values,mp_read_rest.
 pose proof(mp_data_window_array (Z.to_nat n) F p) as HV.
 rewrite Z2Nat.id in HV by lia;apply HV;exact Hwin.
Qed.

Definition mp_neon_active F PT table offset K group done count lo hi (V:list Z):Prop :=
 forall j,0<=j<count ->Znth j V 0=bits32(mp_after_groups F PT table offset K group(done+j)lo hi).

Definition mp_output_cells4 O p := mp_ovalues_n O p 4.
