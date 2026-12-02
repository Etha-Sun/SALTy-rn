for p in ['W09/XC_W09.v', 'W09/part2.txt']:
    s = open(p).read()
    old = "(* IntArray (signed) lanes S of W09 <-> unsigned cells map u32 S *)"
    new = """Lemma s32_id : forall a, -2147483648 <= a < 2147483648 -> s32 a = a.
Proof. intros a H. rewrite <- (s32_u32_id a H) at 1. unfold s32, u32. rewrite Zmod_mod. reflexivity. Qed.

(* IntArray (signed) lanes S of W09 <-> unsigned cells map u32 S *)"""
    assert old in s
    s = s.replace(old, new)
    s = s.replace("  rewrite s32_u32_id by lia. reflexivity.\nQed.", "  rewrite s32_id by lia. reflexivity.\nQed.")
    open(p, 'w').write(s)
