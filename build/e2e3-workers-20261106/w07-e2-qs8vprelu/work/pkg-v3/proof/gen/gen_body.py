#!/usr/bin/env python3
"""Emit the proof body of Module Checked_flat (one Lemma per QCP verification condition of the RVV kernel).
Uniform tactics for the routine VCs, hand proofs (hand.v.in) for the loop-invariant / return VCs.
usage: gen_body.py <flat_goal.v> <hand.v.in> <body_prefix.v> <VLEN> <out.v>"""
import re
import sys

goal, hand_f, prefix_f, vlen, out = sys.argv[1:6]
s = open(goal).read()
mt = s[s.index("Module Type VC_Correct"):]
names = re.findall(r"proof_of_xnn_qs8_vprelu_ukernel__rvv_u1v_([a-z_0-9]+)", mt)
P = "xnn_qs8_vprelu_ukernel__rvv_u1v_"
L = str(int(vlen) // 8)
hand = open(hand_f).read().replace("@L@", L)
hand_names = dict(re.findall(r"^Lemma proof_of_" + P + r"(\w+) : .*?\nProof\.(.*?)\nQed\.", hand, re.S | re.M))
UND = ("Model.UndefStructPredvint8m1_t, Model.UndefStructPredvint16m2_t, Model.UndefStructPredvint32m4_t, "
       "Model.UndefStructPredvfloat32m4_t, Model.UndefStructPredvbool8_t")
fin = [open(prefix_f).read()]
for n in names:
    T = P + n
    if n in hand_names:
        tacs = hand_names[n]
    elif n.startswith("safety"):
        tacs = "\n  unfold %s; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_char; lia)." % T
    elif n in ("entail_wit_1", "entail_wit_2", "return_wit_1"):
        sys.exit("missing hand proof for " + n)
    elif n.endswith("_pure"):
        tacs = "\n  unfold %s; (try right); intros; entailer!. all: try kvsl." % T
    else:
        pre = "intros _; unfold %s_aux; intros" % T if (n + "_pure") in names else "intros"
        tacs = ("\n  unfold %s; %s; entailer!.\n  all: try apply Z.rem_1_r.\n  all: try (rewrite sizeof_char; apply Z.rem_1_r).\n  all: try kvsl.\n"
                "  all: try (unfold %s; csimpl; entailer!).\n  all: try (match goal with H : Zlength _ = _ |- _ |-- _ => rewrite H; entailer! end).\n"
                "  all: try ksub.\n  all: try (match goal with H : ?k = ?x - ?y |- _ |-- _ => rewrite H; entailer! end).\n  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!)." % (T, pre, UND))
    fin.append("Lemma proof_of_%s : %s.\nProof.%s\nQed.\n" % (T, T, tacs))
open(out, "w").write("\n".join(fin))
print("\n".join(names), file=open(out + ".names", "w"))
