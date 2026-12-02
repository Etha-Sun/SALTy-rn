#!/usr/bin/env python3
"""Emit Checked.v for the bridge unit: one Lemma per QCP verification condition (hand proofs from hand.v, uniform tactic otherwise).
usage: gen_bridge_body.py <flat_goal.v> <header.v> <hand.v> <out.v>"""
import re
import sys

goal, hdr, hand_f, out = sys.argv[1:5]
explore = sys.argv[5] if len(sys.argv) > 5 else None
s = open(goal).read()
mt = s[s.index("Module Type VC_Correct"):]
names = re.findall(r"Axiom proof_of_(\w+) :", mt)
hand = dict(re.findall(r"^Lemma proof_of_(\w+) : .*?\nProof\.(.*?)\nQed\.", open(hand_f).read(), re.S | re.M))
body = [open(hdr).read()]
for n in names:
    if n in hand:
        tacs = hand[n]
    else:
        pre = ("intros _; unfold %s_aux; intros" % n) if (n + "_pure") in names else "try (intros _); intros"
        tacs = (" unfold %s; %s; entailer!.\n all: try (unfold INT_MAX, INT_MIN; simpl; lia).\n"
                " all: try (rewrite sizeof_uchar; lia).\n" % (n, pre))
    if n == explore:
        body.append("Lemma proof_of_%s : %s.\nProof.%s\nShow.\nAbort.\nLemma proof_of_%s : %s.\nProof. Admitted.\n" % (n, n, tacs, n, n))
        continue
    body.append("Lemma proof_of_%s : %s.\nProof.%s\nQed.\n" % (n, n, tacs))
body.append("End Checked_flat.\n")
body.append("".join("Print Assumptions Checked_flat.proof_of_%s.\n" % n for n in names))
open(out, "w").write("\n".join(body))
open(out + ".names", "w").write("\n".join(names))
print(len(names), "VCs;", len(hand), "hand proofs")
