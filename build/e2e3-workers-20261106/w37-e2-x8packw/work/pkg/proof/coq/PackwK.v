(* Ghost functions and opaque assertion names used by the annotated RVV units of the x8c8 packer.
   Every assertion name below is a Definition equal to a plain array assertion; the distinct names only keep QCP's
   existential matching of callee preconditions from binding to the wrong array (QCP-FINDING-existential-match.md).
   Nothing here is an axiom. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VektoRvv Require Import RvvModel.
From PackwRef Require Import PackwRef.
Local Open Scope Z_scope.
Local Open Scope sets.
Import Snaive_C_Rules64.
Local Open Scope sac.

Definition zeros (n : Z) : list Z := zgen n (fun _ => 0).
Definition zmin (a b : Z) : Z := Z.min a b.
Definition zmax (a b : Z) : Z := Z.max a b.

(* K tile of 8 rows: row r starts at byte offset [Znth r offs] of X; kb-th group of 8 bytes of row r goes to bytes
   64 kb + 8 r .. 64 kb + 8 r + 7; bytes past kc are zero. *)
Definition pack_k8 (kc : Z) (X : list Z) (o0 o1 o2 o3 o4 o5 o6 o7 : Z) : list Z :=
  let offs := o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil in
  zgen (64 * kbc kc) (fun p =>
    let kb := p / 64 in let r := (p mod 64) / 8 in let j := p mod 8 in
    if kb * 8 + j <? kc then Znth (Znth r offs 0 + kb * 8 + j) X 0 else 0).

Definition tail_row (r : Z) (L : list Z) : list Z := L ++ zeros (8 - r).

Definition win_ok (b n p len : Z) : Prop := b <= p /\ p - b + len <= n.
Definition bwin_ok (bb nn p nw : Z) : Prop := bb <= p /\ (p - bb) mod 4 = 0 /\ (p - bb) / 4 + nw <= nn.

Definition out_pfx (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.
Definition tail_out (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.
Definition kout (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.
Definition out_done (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.
Definition out_rest (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.
Definition hdr_slot (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.
Definition hdr_out (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.
Definition hdr_keep (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.
Definition hdr_done (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.

Definition bias_flag (hb p : Z) : Prop := (hb = 0 /\ p = 0) \/ (hb = 1 /\ p <> 0).

Definition bytes_of_words (l : list Z) : list Z := rv_vreinterpret_u32_u8 l.

Definition pack_refh (g nc kc extra : Z) (X : list Z) (hb : Z) (Bl O0 : list Z) : list Z :=
  pack_ref g nc kc extra X (if hb =? 0 then None else Some Bl) O0.

(* header of block (group gg, 8-row block nb) as written by the kernel, given the initial header bytes O0h:
   [woff] = index of the first bias word of the block, [nrows] = number of valid rows *)
Definition hdr_val (hb : Z) (Bl : list Z) (woff nrows : Z) (O0h : list Z) : list Z :=
  if hb =? 0 then zeros 32
  else zgen 32 (fun o => if o / 4 <? nrows then word_byte (Znth (woff + o / 4) Bl 0) (o mod 4) else Znth o O0h 0).

Definition ofs2 (a b : Z) : Z := a * b.
Definition ofs3 (a b c : Z) : Z := a * b * c.
Definition out_buf (p n : Z) (l : list Z) : Assertion := UCharArray.full p n l.
(* whole output buffer when the first D bytes are finished (content REF) and the rest still holds the initial content O0 *)
Definition pbuf (REF O0 : list Z) (D : Z) : list Z := sublist 0 D REF ++ sublist D (Zlength O0) O0.
Definition bnd_ok (X Bl O0 : list Z) (wb ob bb hb g nc kc extra NT bias : Z) : Prop :=
  0 <= wb /\ 0 <= ob /\ 0 <= bb /\ 0 <= g /\ 0 <= nc /\ 0 <= kc /\ 0 <= extra /\ Zlength X = g * nc * kc /\ Zlength Bl = hb * g * nc /\ Zlength O0 = NT /\
  wb + g * nc * kc <= 2 ^ 64 /\ ob + NT + extra < 2 ^ 64 /\ bb + 4 * hb * g * nc <= 2 ^ 64 /\
  NT = g * ((nc + 7) / 8) * (32 + 64 * ((kc + 7) / 8) + extra) - extra.
