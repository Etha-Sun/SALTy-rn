for p in ['W09/XC_W09.v', 'W09/part2.txt']:
    s = open(p).read()
    old = "Proof. intros a H. rewrite <- (s32_u32_id a H) at 1. unfold s32, u32. rewrite Zmod_mod. reflexivity. Qed."
    new = """Proof.
  intros a H. unfold s32.
  destruct (Z_lt_ge_dec a 0).
  - replace (a mod 4294967296) with (a + 4294967296) by (apply Z.mod_unique_pos with (q := -1); lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. lia.
  - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed."""
    assert old in s
    open(p, 'w').write(s.replace(old, new))
