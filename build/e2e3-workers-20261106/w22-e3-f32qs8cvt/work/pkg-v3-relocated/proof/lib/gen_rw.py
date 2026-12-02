#!/usr/bin/env python3
"""usage: gen_rw.py c16 c8 c4 > tactic  (tactic for return_wit with batch = 16*c16 + 8*c8 + 4*c4; c16 = 1 only here)"""
import sys

def gen(c16, c8, c4):
    B = 16 * c16 + 8 * c8 + 4 * c4
    f = B // 4
    L = []
    a = L.append
    a("right; intros.")
    a("assert (Hb : batch = %d) by (rewrite sizeof_float in *; change (2*4) with 8 in *; change (1*4) with 4 in *; change (4*4) with 16 in *; lia)." % B)
    a("subst batch.")
    a("replace (Z.shiftr %d 2) with %d in * by reflexivity." % (B, f))
    a("rewrite sizeof_float in *. rewrite sizeof_char in *.")
    a("entailer!.")
    a("1: subst input output.")
    a("1: replace (Z.shiftr batch_pre 2) with (k + %d) by lia." % f)
    a("1: repeat (rewrite cvt8_exp by zlen).")
    if c16:
        a("1: rewrite sublist_step by kst.")
        a("1: rewrite sublist_nest0 by kst.")
        a("1: replace (4 + 4) with 8 by reflexivity.")
    else:
        a("1: rewrite sublist_nest0 by kst.")
    # stores: segments (kind, shift-terms, start, len)
    segs = []
    p = 0
    vext_chain = []  # shifts applied so far
    if c16:
        segs.append(("u32", [], 0, 4)); p = 4; vext_chain = [4]
    if c8:
        segs.append(("u16", list(vext_chain), p, 2)); p += 2; vext_chain = [2] + vext_chain
    if c4:
        segs.append(("s8", list(vext_chain), p, 1)); p += 1
    assert p == f or True
    for kind, sh, st, ln in segs:
        if kind == "u32":
            a("1: rewrite st32z by sd.")
        elif kind == "u16":
            if not sh: a("1: rewrite st16z by sd.")
            else: a("1: rewrite (st16o _ %d) by sd." % sh[0])
        else:
            if not sh: a("1: rewrite st8z by sd.")
            elif len(sh) == 1: a("1: rewrite (st8o _ %d) by sd." % sh[0])
            else:
                a("1: rewrite vext_vext by sd.")
                a("1: rewrite (st8o _ (%s)) by sd." % " + ".join(str(x) for x in sh))
    a("1: repeat rewrite sublist_cvt.")
    if not c16:
        a("1: repeat rewrite sublist_app_l by (first [ kst | zlen_le ]).")
    a("1: repeat rewrite sublist_nest by kst.")
    # normalisations of sublist indices
    reps = []
    def term(ts):
        return " + ".join(str(x) for x in ts + ["k"])
    def addrep(ts, val):
        t = term(ts)
        tgt = "k" if val == 0 else "(k + %d)" % val
        if t != "k" and t != "k + %d" % val:
            reps.append("1: try replace (%s) with %s by lia." % (t, tgt))
    # segment indices
    for kind, sh, st, ln in segs:
        if kind == "u32": lo, hi = [0], [4]
        elif kind == "u16": lo, hi = (sh if sh else [0]), (sh if sh else [0]) + [2]
        else:
            lo = sh if sh else [0]
            hi = lo + [1]
        lov = sum(lo); hiv = sum(hi)
        addrep(lo, lov); addrep(hi, hiv)
    for kind, sh, st, ln in segs:
        if not sh: addrep([ln], ln)
    # input pieces
    if c16:
        addrep([0, 4], 4)
        addrep([4, 4], 8)
    else:
        addrep([4], 4)
    addrep([f, 4, "- 4", "+ 4"][:0] or [], 0) if False else None
    for r in dict.fromkeys(reps): a(r)
    if not c16:
        a("1: try replace (%d + 4 + k) with (k + 4 + %d) by lia." % (f, f))
        a("1: try replace (%d + 4 - 4) with %d by reflexivity." % (f, f))
    a("1: try replace (%d + 4 - 4 + 4 + k) with (k + %d) by lia." % (f, f + 4))
    a("1: try replace (%d + 4 - 4 - 4) with (%d) by reflexivity." % (f, f - 4))
    # undef tail
    und = " - ".join([str(f)] + [str(s[3]) for s in segs])
    a("1: try replace (%s) with 0 by reflexivity." % und)
    a("1: replace (Z.land %d (4 * 4)) with %d by reflexivity." % (B, 16 * c16))
    a("1: try rewrite CharArray.undef_full_empty.")
    # output merges
    cum = 0
    for i, (kind, sh, st, ln) in enumerate(segs):
        if i == 0:
            a("1: sep_apply (out_merge output_pre k %d (output_pre + k * 1))." % ln)
            a("1: rewrite (cvt_split zp sc A k %d) by kst." % ln)
            cum = ln
        else:
            prev = segs[:i]
            addr = " + ".join(str(s[3]) for s in prev)
            addr = "(%s)" % addr if len(prev) > 1 else addr
            a("1: sep_apply (out_merge output_pre (k + %d) %d (output_pre + k * 1 + %s * 1))." % (cum, ln, addr))
            if i >= 2 or True:
                pass
            tot = cum + ln
            # result length printed as (k + cum + ln)
            if i >= 1:
                a("1: try replace (k + %d + %d) with (k + %d) by lia." % (cum, ln, tot))
            a("1: rewrite (cvt_split2 zp sc A (k + %d) (k + %d)) by kst." % (cum, tot))
            cum = tot
    # input merges
    if c16:
        a("1: sep_apply (in_adv input_pre k 4 (input_pre + k * 4) A).")
        a("1: try replace (k + 8) with (k + 4 + 4) by lia.")
        a("1: sep_apply (in_adv input_pre (k + 4) 4 (input_pre + k * 4 + 16) A).")
        if f > 4:
            a("1: try replace (k + %d) with (k + 4 + 4 + %d) by lia." % (f + 4, f - 4))
            a("1: sep_apply (in_adv input_pre (k + 4 + 4) %d (input_pre + k * 4 + 8 * 4) A)." % (f - 4))
            a("1: replace (k + 4 + 4 + %d) with (k + %d + 4) by lia." % (f - 4, f))
        a("1: rewrite (sublist_all A (k + %d + 4)) by kst." % f)
    else:
        a("1: sep_apply (in_adv input_pre k 4 (input_pre + k * 4 + 0) A).")
        a("1: sep_apply (in_adv input_pre (k + 4) %d (input_pre + k * 4 + 4 * 4) A)." % f)
        a("1: replace (k + 4 + %d) with (k + %d + 4) by lia." % (f, f))
        a("1: rewrite (sublist_all A (k + %d + 4)) by kst." % f)
    a("1: entailer!.")
    a("all: first [ reflexivity | kst ].")
    return "\n".join(L) + "\n"

if __name__ == "__main__":
    c16, c8, c4 = (int(x) for x in sys.argv[1:4])
    sys.stdout.write(gen(c16, c8, c4))
