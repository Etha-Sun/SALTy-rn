p = 'W10/XC_W10.v'
s = open(p).read()
a = s.index("Lemma xc_W10_vmslt_vx_list")
b = s.index("Lemma xc_W10_vfmerge_vfm_list")
new = """Lemma s32_id : forall a, -2147483648 <= a < 2147483648 -> s32 a = a.
Proof.
  intros a H. unfold s32.
  destruct (Z_lt_ge_dec a 0).
  - replace (a mod 4294967296) with (a + 4294967296) by (apply Z.mod_unique_pos with (q := -1); lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. lia.
  - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.
Lemma s32_W10 : forall z, cell z -> W10B.s32 z = s32 z.
Proof.
  intros z H. unfold cell in H. unfold W10B.s32, s32, W10B.M32. rewrite Z.mod_small by lia.
  destruct (Z_lt_dec z 2147483648).
  - rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.

Lemma xc_W10_vmslt_vx_list : forall vl X s, 0 <= vl -> -2147483648 <= s < 2147483648 ->
  (forall j, 0 <= j < vl -> cell (Znth j X 0)) ->
  W10R.vmslt_vx_list vl X s = rv_vmslt_vx_list vl X s.
Proof.
  intros vl X s Hv Hs Hc. unfold W10R.vmslt_vx_list, W10R.vmap1, rv_vmslt_vx_list, vmap1. apply (vgen_ext 0); [exact Hv|].
  intros j Hj. unfold W10L.rvv_vmslt_vx, rv_slt32. rewrite s32_W10 by (apply Hc; exact Hj). rewrite (s32_id s) by lia. reflexivity.
Qed.

"""
open(p, 'w').write(s[:a] + new + s[b:])
