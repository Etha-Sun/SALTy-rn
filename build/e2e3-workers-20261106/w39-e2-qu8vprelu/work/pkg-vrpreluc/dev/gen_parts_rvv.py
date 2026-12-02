#!/usr/bin/env python3
"""Emit the proofs of all VCs of an RVV unit as parallel Part files plus Checked.v (module ascription to VC_Correct).
usage: gen_parts_rvv.py <kernel> <vlen> <flat_goal.v> <header.v.in> <hand.v|-> <out_dir> <nparts>
Part<i>.v: top-level Lemmas (each followed by Print Assumptions); Checked.v: Module Checked_flat : flat_goal.VC_Correct whose
fields are the part lemmas.  Every VC gets exactly one proof: the hand proof or the uniform tactic."""
import re
import sys

K, V, goal, hdr_f, hand_f, out, nparts = sys.argv[1:8]
nparts = int(nparts)
KER = "xnn_qu8_%s_ukernel__rvv_u1v" % K
NS = "PreluRvv%s" % V
s = open(goal).read()
mt = s[s.index("Module Type VC_Correct"):]
names = re.findall(r"Axiom proof_of_%s_(\w+) :" % KER, mt)
hand = open(hand_f).read() if hand_f != "-" else ""
if re.search(r"\b(Admitted|Admit|admit|Abort|Axiom|Parameter)\b", hand):
    sys.exit("hand file contains Admitted/admit/Abort/Axiom/Parameter")
hand_names = dict(re.findall(r"^Lemma proof_of_" + KER + r"_(\w+) : .*?\nProof\.(.*?)\nQed\.", hand, re.S | re.M))
UND = ", ".join("Model.UndefStructPred" + t for t in
                ("vuint8m1_t", "vbool8_t", "vint32m4_t", "vuint32m4_t", "vfloat32m4_t", "vint16m2_t", "vuint16m2_t"))
hdr = open(hdr_f).read().replace("@NS@", NS)
cut = hdr.index("Module Checked_flat")
part_hdr = hdr[:cut]
checked_mod = hdr[cut:]
lemmas = []
for n in names:
    T = KER + "_" + n
    if n in hand_names:
        tacs = hand_names[n]
    else:
        if n.endswith("_pure"):
            pre = "unfold %s; (try right); intros" % T
        elif (n + "_pure") in names:
            pre = "unfold %s; intros _; unfold %s_aux; intros" % (T, T)
        else:
            pre = "unfold %s; intros" % T
        tacs = ("\n  %s; entailer!.\n  all: try (unfold INT_MAX, INT_MIN; simpl; lia).\n  all: try (rewrite sizeof_uchar; lia).\n"
                "  all: try (unfold %s; csimpl; entailer!).\n  all: try ukern_close." % (pre, UND))
    lemmas.append((n, "Lemma proof_of_%s : %s.\nProof.%s\nQed.\nPrint Assumptions proof_of_%s.\n" % (T, T, tacs, T)))
unused = set(hand_names) - set(names)
if unused:
    sys.exit("hand proofs for unknown VCs: %s" % sorted(unused))
parts = [[] for _ in range(nparts)]
for i, (n, t) in enumerate(lemmas):
    parts[i % nparts].append((n, t))
for k, p in enumerate(parts):
    open("%s/Part%02d.v" % (out, k), "w").write(part_hdr + "\n" + "\n".join(t for _, t in p))
body = "".join("Definition proof_of_%s_%s := Part%02d.proof_of_%s_%s.\n" % (KER, n, k, KER, n) for k, p in enumerate(parts) for n, _ in p)
imports = "".join("From %sParts Require Part%02d.\n" % (NS, k) for k in range(nparts))
open(out + "/Checked.v", "w").write(part_hdr + "\n" + imports + checked_mod + body + "End Checked_flat.\n")
open(out + "/names.txt", "w").write("\n".join(n for n, _ in lemmas) + "\n")
print(len(names), "VCs;", len(hand_names), "hand proofs;", nparts, "parts")
