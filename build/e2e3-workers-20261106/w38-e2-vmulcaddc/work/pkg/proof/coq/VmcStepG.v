(* VmcStepG: the store step lemmas of VmcStep for an arbitrary row/channel value function (used by the x86 side:
   store of w lanes, w in {4, 2, 1}, from a list of fp32 whose lanes are the cell values). *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Require Import Vmc.VmcSpec Vmc.VmcMem Vmc.VmcLists.

(* first store of the tile (row 2p, channels [jd, jd+vl)); afterwards the window of the second row is cut out again *)
Lemma step_g0 : forall (val : Z -> Z -> fp32) cf osf R p jd vl a (Vs : list fp32) outp o0 o1,
  0 < cf -> cf <= osf -> 0 <= p -> 0 <= jd -> 0 <= vl -> jd + vl <= cf ->
  2 * p <= R - 1 -> (a = 0 -> 2 * p + 1 <= R - 1) -> (a = 0 \/ a = 1) ->
  Zlength Vs = vl -> (forall u, 0 <= u < vl -> Znth u Vs fz = val (2 * p) (jd + u)) ->
  o0 = outp + (2 * p * osf + jd) * sizeof(FLOAT) ->
  o1 = outp + (2 * p * osf + jd + (1 - a) * osf) * sizeof(FLOAT) ->
  FloatArray.full o0 vl Vs **
  FloatArray.mixed_full outp (2 * p * osf + jd)
    (msub 0 (2 * p * osf + jd) (g_mem val cf osf ((R - 1) * osf + cf) p jd jd)) **
  FloatArray.mixed_full (outp + (2 * p * osf + jd + vl) * sizeof(FLOAT)) ((R - 1) * osf + cf - (2 * p * osf + jd) - vl)
    (msub (2 * p * osf + jd + vl) ((R - 1) * osf + cf) (g_mem val cf osf ((R - 1) * osf + cf) p jd jd))
  |--
  FloatArray.mixed_full outp (2 * p * osf + jd + (1 - a) * osf)
    (msub 0 (2 * p * osf + jd + (1 - a) * osf) (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd)) **
  FloatArray.undef_full o1 vl **
  FloatArray.mixed_full (outp + (2 * p * osf + jd + (1 - a) * osf + vl) * sizeof(FLOAT))
    ((R - 1) * osf + cf - (2 * p * osf + jd + (1 - a) * osf) - vl)
    (msub (2 * p * osf + jd + (1 - a) * osf + vl) ((R - 1) * osf + cf)
       (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd)).
Proof.
  intros val cf osf R p jd vl a Vs outp o0 o1 Hcf Hcfos Hp Hjd Hvl Hjv H2p Ha1 Ha HV HVu H0 H1.
  assert (Hos : 0 < osf) by lia.
  assert (Hm0 : 0 <= (R - 1 - 2 * p) * osf) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hp0 : 0 <= 2 * p * osf) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hb0 : 2 * p * osf + jd + vl <= (R - 1) * osf + cf) by nia.
  assert (Hb1 : 2 * p * osf + jd + (1 - a) * osf + vl <= (R - 1) * osf + cf).
  { destruct Ha as [Ha | Ha]; subst a.
    - pose proof (Ha1 eq_refl) as H3.
      assert (0 <= (R - 1 - (2 * p + 1)) * osf) by (apply Z.mul_nonneg_nonneg; lia). nia.
    - nia. }
  assert (Hoff1 : 0 <= 2 * p * osf + jd + (1 - a) * osf).
  { destruct Ha as [Ha | Ha]; subst a; nia. }
  subst o0 o1.
  unfold msub.
  sep_apply (window_merge outp ((R - 1) * osf + cf) (2 * p * osf + jd) vl
    (sublist 0 (2 * p * osf + jd) (g_mem val cf osf ((R - 1) * osf + cf) p jd jd)) Vs
    (sublist (2 * p * osf + jd + vl) ((R - 1) * osf + cf) (g_mem val cf osf ((R - 1) * osf + cf) p jd jd))); [| lia | lia | lia].
  assert (Hw : sublist 0 (2 * p * osf + jd) (g_mem val cf osf ((R - 1) * osf + cf) p jd jd) ++ some_all Vs ++
               sublist (2 * p * osf + jd + vl) ((R - 1) * osf + cf) (g_mem val cf osf ((R - 1) * osf + cf) p jd jd)
               = g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd).
  { apply (g_mem_write0 val cf osf ((R - 1) * osf + cf) R p jd jd vl); try lia; try exact HVu. }
  rewrite Hw.
  sep_apply (window_split outp ((R - 1) * osf + cf) (2 * p * osf + jd + (1 - a) * osf) vl
    (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd)); [| lia | lia | lia].
  entailer!.
Qed.

(* second store of the tile (row 2p+(1-a)); afterwards the whole array is one mixed array again *)
Lemma step_g1 : forall (val : Z -> Z -> fp32) cf osf R p jd vl a (Vs : list fp32) outp o1,
  0 < cf -> cf <= osf -> 0 <= p -> 0 <= jd -> 0 <= vl -> jd + vl <= cf ->
  2 * p <= R - 1 -> (a = 0 -> 2 * p + 1 <= R - 1) -> (a = 1 -> 2 * p = R - 1) -> (a = 0 \/ a = 1) ->
  Zlength Vs = vl -> (forall u, 0 <= u < vl -> Znth u Vs fz = val (2 * p + (1 - a)) (jd + u)) ->
  o1 = outp + (2 * p * osf + jd + (1 - a) * osf) * sizeof(FLOAT) ->
  FloatArray.mixed_full outp (2 * p * osf + jd + (1 - a) * osf)
    (msub 0 (2 * p * osf + jd + (1 - a) * osf) (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd)) **
  FloatArray.full o1 vl Vs **
  FloatArray.mixed_full (outp + (2 * p * osf + jd + (1 - a) * osf + vl) * sizeof(FLOAT))
    ((R - 1) * osf + cf - (2 * p * osf + jd + (1 - a) * osf) - vl)
    (msub (2 * p * osf + jd + (1 - a) * osf + vl) ((R - 1) * osf + cf)
       (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd))
  |--
  FloatArray.mixed_full outp ((R - 1) * osf + cf) (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) (jd + vl)).
Proof.
  intros val cf osf R p jd vl a Vs outp o1 Hcf Hcfos Hp Hjd Hvl Hjv H2p Ha1 Ha1' Ha HV HVu H1.
  assert (Hos : 0 < osf) by lia.
  assert (Hp0 : 0 <= 2 * p * osf) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hoff1 : 0 <= 2 * p * osf + jd + (1 - a) * osf).
  { destruct Ha as [Ha | Ha]; subst a; nia. }
  assert (Hb1 : 2 * p * osf + jd + (1 - a) * osf + vl <= (R - 1) * osf + cf).
  { destruct Ha as [Ha | Ha]; subst a.
    - pose proof (Ha1 eq_refl) as H3.
      assert (0 <= (R - 1 - (2 * p + 1)) * osf) by (apply Z.mul_nonneg_nonneg; lia). nia.
    - assert (0 <= (R - 1 - 2 * p) * osf) by (apply Z.mul_nonneg_nonneg; lia). nia. }
  subst o1.
  unfold msub.
  sep_apply (window_merge outp ((R - 1) * osf + cf) (2 * p * osf + jd + (1 - a) * osf) vl
    (sublist 0 (2 * p * osf + jd + (1 - a) * osf) (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd)) Vs
    (sublist (2 * p * osf + jd + (1 - a) * osf + vl) ((R - 1) * osf + cf) (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd))); [| lia | lia | lia].
  assert (Hw : sublist 0 (2 * p * osf + jd + (1 - a) * osf) (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd) ++
               some_all Vs ++
               sublist (2 * p * osf + jd + (1 - a) * osf + vl) ((R - 1) * osf + cf) (g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) jd)
               = g_mem val cf osf ((R - 1) * osf + cf) p (jd + vl) (jd + vl)).
  { destruct Ha as [Ha | Ha]; subst a.
    - pose proof (Ha1 eq_refl) as H3.
      replace (2 * p * osf + jd + (1 - 0) * osf) with ((2 * p + 1) * osf + jd) by ring.
      replace (2 * p * osf + jd + (1 - 0) * osf + vl) with ((2 * p + 1) * osf + jd + vl) by ring.
      replace (2 * p + (1 - 0)) with (2 * p + 1) in HVu by ring.
      apply (g_mem_write1 val cf osf ((R - 1) * osf + cf) R p (jd + vl) jd vl); try lia; try exact HVu.
    - pose proof (Ha1' eq_refl) as H3.
      replace (2 * p * osf + jd + (1 - 1) * osf) with (2 * p * osf + jd) by ring.
      replace (2 * p * osf + jd + (1 - 1) * osf + vl) with (2 * p * osf + jd + vl) by ring.
      replace (2 * p + (1 - 1)) with (2 * p) in HVu by ring.
      apply (g_mem_write_alias val cf osf ((R - 1) * osf + cf) R p (jd + vl) jd (jd + vl) vl); try lia; try exact HVu. }
  rewrite Hw.
  entailer!.
Qed.
