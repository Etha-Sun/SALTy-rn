From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Model Require Import CommonAuto.
From Qs8Neon Require Import Layout.
From Qs8Model Require Import MemoryModel BorrowWindow ReadFacts ByteViews NeonConstants.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac c18n_layout := unfold UndefStructPredfloat32x4_t,UndefStructPredint32x4_t,
UndefStructPreduint32x2_t,UndefStructPredint16x4_t,UndefStructPreduint16x4_t,
UndefStructPredint16x8_t,UndefStructPredint8x8_t in *;repeat rewrite c18_local_field in *.
Ltac c18n_auto := intros;subst;c18_norm;subst;c18n_layout;
 rewrite ?qm_magic_integer,?qm_magic_decimal in *;
 try (match goal with |- context[rd_mem ?MM] => prop_apply(rd_mem_typed MM);Intros end);
 entailer!;c18_norm;subst;try congruence;try lia;try reflexivity;
 try apply Zlength_nonneg;try (apply rd_mem_borrow_z;auto;lia);
 try (apply qs8_typed_erase;assumption);try (c18_array_close);
 try (c18_full_undef;cancel).
