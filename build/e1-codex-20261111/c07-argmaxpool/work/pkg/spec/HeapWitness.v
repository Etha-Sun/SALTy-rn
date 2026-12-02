From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv Witness MemoryConstruction MixedWindows.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition M0 (p:Z) : mem_var := if p =? 56 then value 40 else value 0.
Definition zero : fp32 := of32 0.
Lemma zero_bits : bits_of_fp32 zero=0.
Proof. vm_compute;reflexivity. Qed.
Lemma M0_zero : forall p,p<>56->M0 p=value 0.
Proof. intros p H;unfold M0;destruct(Z.eqb_spec p 56);[contradiction|reflexivity]. Qed.
Lemma zero_cell : forall x,isvalidptr_float x->(forall i,0<=i<4->x+i<>56)->float_cell_memory M0 x zero.
Proof.
 intros x HV HM. split;[assumption| ]. split;[rewrite zero_bits;lia|].
 intros i Hi. rewrite M0_zero by(apply HM;assumption). rewrite zero_bits.
 rewrite Z.div_0_l by(apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma zero_cells : forall n x,
 0<=x->x mod 4=0->x+4*Z.of_nat n<=addr_max_unsigned ->
 (x+4*Z.of_nat n<=56 \/56<x)->float_cells_memory M0 x (repeat zero n).
Proof.
 induction n;intros x Hx HA HB HG;cbn [repeat float_cells_memory];[exact I|].
 rewrite Nat2Z.inj_succ in HB,HG.
 split.
 - apply zero_cell.
   + unfold isvalidptr_float,aligned_4;repeat split;try assumption;lia.
   + intros i Hi;lia.
 - apply IHn;try lia. rewrite Z.add_mod by lia. rewrite HA;reflexivity.
Qed.
Lemma zero_float_array : forall x,(x=40 \/x=64 \/x=80)->
 FloatArray.full x 4 [zero;zero;zero;zero] (stt M0 x (x+16)).
Proof.
 intros x HX. assert(Hcells:float_cells_memory M0 x (repeat zero 4)).
 { apply zero_cells;destruct HX as [-> | [-> | ->]];vm_compute;intuition congruence. }
 unfold FloatArray.full,store_array.
 pose proof(cells_store (repeat zero 4) M0 x 0 4 ltac:(reflexivity))as H.
 replace(x+0*4)with x in H by lia.
 change(Zlength(repeat zero 4))with 4 in H.
 replace(x+0*4+4*4)with(x+16)in H by lia.
 apply H;assumption.
Qed.
Lemma float_zero_uint : forall p,store_float p zero |--store_uint p 0.
Proof.
 intros p. unfold store_float,store_uint.
 change(bits_of_float_value zero)with(Some 0).
 unfold isvalidptr_float,isvalidptr_int. entailer!.
Qed.
Lemma float_quad_uint : forall p,
 FloatArray.full p 4 [zero;zero;zero;zero] |--UIntArray.full p 4 [0;0;0;0].
Proof.
 intros p. unfold FloatArray.full,UIntArray.full,store_array.
 simpl. unfold StoreFloatAsElement.storeA,StoreUIntAsElement.storeA.
 csimpl. repeat rewrite Z.add_0_r. Intros.
 sep_apply(float_zero_uint p).
 sep_apply(float_zero_uint (p+4)).
 sep_apply(float_zero_uint (p+8)).
 sep_apply(float_zero_uint (p+12)).
 entailer!.
Qed.
Lemma ptr_single_full : forall p v,p # Ptr |-> v |--PtrArray.full p 1 [v].
Proof.
 intros p v. unfold PtrArray.full,store_array. simpl.
 unfold StorePtrAsElement.storeA. repeat rewrite Z.add_0_r. entailer!.
Qed.
Lemma input_mixed : FloatArray.mixed_full 40 4 (env_F example_env) (stt M0 40 56).
Proof.
 pose proof(zero_float_array 40 ltac:(auto))as H.
 pose proof(FloatArray.full_split_to_full 40 1 4 [zero;zero;zero;zero] ltac:(lia))as HS.
 unfold StoreFloatAsElement.sizeA in HS. change(sizeof(FLOAT))with 4 in HS.
 cbn [sublist]in HS. replace(40+1*4)with 44 in HS by lia. replace(4-1)with 3 in HS by lia.
 assert(HU:FloatArray.full 40 1 [zero] **FloatArray.full 44 3 [zero;zero;zero] |--FloatArray.mixed_full 40 4 (env_F example_env)).
 { sep_apply(FloatArray.full_to_undef_full 44 3 [zero;zero;zero]).
   Intros. change(FloatArray.undef_full 44 3 **FloatArray.full 40 1 [zero] |--FloatArray.mixed_full 40 4 (some_pre [zero] 3)).
   eapply derivable1_trans;[apply derivable1_sepcon_comm|apply float_prefix_join4]. }
 eapply HU. eapply HS. exact H.
Qed.
Lemma output_mixed : FloatArray.mixed_full 64 4 (env_O example_env) (stt M0 64 80).
Proof.
 pose proof(zero_float_array 64 ltac:(auto))as H.
 assert(HU:FloatArray.full 64 4 [zero;zero;zero;zero] |--FloatArray.mixed_full 64 4 (env_O example_env)).
 { sep_apply FloatArray.full_to_undef_full.
   change(FloatArray.undef_full 64 4 |--FloatArray.mixed_full 64 4 (repeat (@None fp32) (Z.to_nat 4))).
   apply FloatArray.undef_full_to_mixed_full. }
 exact(HU _ H).
Qed.
Lemma index_mixed : UIntArray.mixed_full 80 4 (env_I example_env) (stt M0 80 96).
Proof.
 pose proof(zero_float_array 80 ltac:(auto))as H.
 pose proof(float_quad_uint 80 _ H)as HI.
 assert(HU:UIntArray.full 80 4 [0;0;0;0] |--UIntArray.mixed_full 80 4 (env_I example_env)).
 { sep_apply UIntArray.full_to_undef_full.
   change(UIntArray.undef_full 80 4 |--UIntArray.mixed_full 80 4 (repeat (@None Z) (Z.to_nat 4))).
   apply UIntArray.undef_full_to_mixed_full. }
 exact(HU _ HI).
Qed.

Lemma pointer_cell : (56 # Ptr |-> 40) (stt M0 56 64).
Proof.
 unfold store_ptr. split;[vm_compute;intuition congruence|].
 change(store_8byte 56 40 (stt M0 56 64)).
 unfold store_8byte.
 exists 40,0,0,0,0,0,0,0. split;[vm_compute;intuition congruence|].
 eapply sepcon_rng with(mid:=57);[lia|lia| |].
 { apply byte_rng with(b:=40);[reflexivity|reflexivity|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=58);[lia|lia| |].
 { apply byte_rng with(b:=0);[reflexivity|reflexivity|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=59);[lia|lia| |].
 { apply byte_rng with(b:=0);[reflexivity|reflexivity|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=60);[lia|lia| |].
 { apply byte_rng with(b:=0);[reflexivity|reflexivity|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=61);[lia|lia| |].
 { apply byte_rng with(b:=0);[reflexivity|reflexivity|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=62);[lia|lia| |].
 { apply byte_rng with(b:=0);[reflexivity|reflexivity|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=63);[lia|lia| |].
 { apply byte_rng with(b:=0);[reflexivity|reflexivity|apply Byte.eqm_refl]. }
 { apply byte_rng with(b:=0);[reflexivity|reflexivity|apply Byte.eqm_refl]. }
Qed.
Lemma table_array : PtrArray.full 56 1 [40] (stt M0 56 64).
Proof. apply(ptr_single_full 56 40);apply pointer_cell. Qed.
Lemma example_heap : pool_heap example_env (env_O example_env) (env_I example_env) (stt M0 40 96).
Proof.
 let R:=constr:(FloatArray.mixed_full 40 4 (env_F example_env) **
  (PtrArray.full 56 1 [40] **
   (FloatArray.mixed_full 64 4 (env_O example_env) **UIntArray.mixed_full 80 4 (env_I example_env))))in
 assert(HR:R (stt M0 40 96)).
 { eapply sepcon_rng with(mid:=56);[lia|lia|exact input_mixed|].
   eapply sepcon_rng with(mid:=64);[lia|lia|exact table_array|].
   eapply sepcon_rng with(mid:=80);[lia|lia|exact output_mixed|exact index_mixed]. }
 assert(Hassoc:(FloatArray.mixed_full 40 4 (env_F example_env) **
  (PtrArray.full 56 1 [40] **
   (FloatArray.mixed_full 64 4 (env_O example_env) **UIntArray.mixed_full 80 4 (env_I example_env)))) |--
 pool_heap example_env (env_O example_env) (env_I example_env)).
 { unfold pool_heap. change(env_fbase example_env)with 40.
   change(env_pbase example_env)with 56. change(env_obase example_env)with 64.
   change(env_ibase example_env)with 80. change(env_P example_env)with [40].
   change(Zlength(env_F example_env))with 4. change(Zlength(env_P example_env))with 1.
   change(Zlength(env_O example_env))with 4. change(Zlength(env_I example_env))with 4.
   entailer!. }
 exact(Hassoc _ HR).
Qed.
Theorem contract_pre_nonempty : exists E vf st,
 pool_valid E /\ vsl_ok 32 vf /\pool_heap E (env_O E) (env_I E) st.
Proof.
 exists example_env,(fun a=>Z.min a 32),(stt M0 40 96).
 split;[exact example_env_valid|]. split;[apply min_vsl_valid;lia|exact example_heap].
Qed.
