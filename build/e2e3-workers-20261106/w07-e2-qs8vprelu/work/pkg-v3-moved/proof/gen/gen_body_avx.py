#!/usr/bin/env python3
"""Emit the proofs of every QCP verification condition of the AVX2 kernel, split into parallel Part files.
usage: gen_body_avx.py <flat_goal.v> <hand.v.in> <parts_header.v.in> <checked_header.v.in> <out_dir> <nparts> <namespace>
Writes <out_dir>/Part00.v .. PartNN.v (top-level Lemmas, each followed by Print Assumptions), <out_dir>/Checked.v (module
ascription to flat_goal.VC_Correct) and <out_dir>/names.txt.  Every VC gets exactly one proof: hand.v.in, or one uniform tactic by VC class."""
import re
import sys

goal, hand_f, ph_f, ch_f, out, nparts, ns = sys.argv[1:8]
nparts = int(nparts)
s = open(goal).read()
mt = s[s.index("Module Type VC_Correct"):]
P = "xnn_qs8_vprelu_ukernel__avx2_u16_"
names = re.findall(r"proof_of_" + P + r"([a-z_0-9]+)", mt)
hand = open(hand_f).read()
m0 = re.search(r"^Lemma ", hand, re.M)
preamble = hand[:m0.start()]
hand_names = dict(re.findall(r"^Lemma proof_of_" + P + r"(\w+) : .*?\nProof\.(.*?)\n(?:Qed)\.", hand, re.S | re.M))
if re.search(r"\b(Admitted|Admit|admit|Abort)\b", hand):
    sys.exit("hand.v.in contains Admitted/admit/Abort")
UND = "Model.UndefStructPred__m256, Model.UndefStructPred__m256i, Model.UndefStructPred__m128i"
lemmas = []
for n in names:
    T = P + n
    if n in hand_names:
        tacs = hand_names[n]
    elif n.startswith("safety"):
        tacs = "\n  unfold %s; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_char; lia); try (rewrite ?sizeof_char, ?Z.mul_1_r in *; first [ lia | congruence ])." % T
    elif n.endswith("_pure"):
        tacs = ("\n  unfold %s; first [ (right; intros) | intros ]; entailer!.\n  all: try (rewrite ?sizeof_char, ?Z.mul_1_r in *).\n  all: try lia.\n"
                "  all: try (rewrite Zlength_plapp2 by lia; lia).\n  all: try (rewrite Zlength_plapp1 by lia; lia).\n"
                "  all: try (rewrite Zlength_sublist by ((try rewrite Zlength_sublist by lia); lia); lia)." % T)
    elif re.match(r"(entail|return)_wit", n):
        i0 = s.index("Definition " + T + " :=")
        i1 = s.index("\nDefinition ", i0 + 5)
        disj = "\n) \\/\n(\n" in s[i0:i1]
        if re.match(r"entail_wit_1[0-5]_[1-7]$", n):
            tacs = "\n  unfold %s; intros; rewrite ?sizeof_char in *; pick_or.\n" % T
        else:
            tacs = ("\n  unfold %s; %s.\n  all: rewrite ?sizeof_char in *.\n  repeat eExists.\n  entailer!.\n  all: rewrite ?sizeof_char in *.\n  all: try assumption.\n  all: try reflexivity.\n  all: try (subst; rewrite ?Z.add_0_r in *; reflexivity).\n  all: try (first [ (apply join4; lia) | sl_eq ]).\n" % (T, "right; intros" if disj else "intros"))
    else:
        pre = "intros _; unfold %s_aux; intros" % T if (n + "_pure") in names else "intros"
        tacs = ("\n  unfold %s; %s;\n  try (prop_apply (char_full_range input_a_pre (batch_pre + 16) A); Intros);\n  try (prop_apply (char_full_range input_b_pre (batch_pre + 16) B); Intros);\n  try (match goal with |- context [CharArray.full ?o ?n ?L] => constr_eq o output_pre; prop_apply (char_full_range o n L); Intros end);\n  entailer!.\n  all: try (rewrite ?sizeof_char in *).\n  all: try assumption.\n  all: try (apply int8_prelu_app; assumption).\n  all: try apply int8_storeu_si64.\n  all: try apply int8_storeu_si32.\n  all: try apply int8_storeu_si16.\n  all: try apply Z.rem_1_r.\n  all: try (rewrite sizeof_char; apply Z.rem_1_r).\n"
                "  all: try (unfold %s; csimpl; entailer!).\n"
                "  all: try (apply char_split3; rewrite ?sizeof_char; lia).\n  all: try (apply int8_list_sublist; assumption).\n"
                "  all: try (rewrite Zlength_plapp2 by lia; lia).\n  all: try (rewrite Zlength_plapp1 by lia; lia).\n  all: try (rewrite ?sizeof_char; rewrite Zlength_sublist by ((try rewrite Zlength_sublist by lia); lia); lia).\n  all: try (rewrite ?sizeof_char; lia).\n  all: try apply UIntArray.full_to_undef_full.\n  all: try (rewrite ?sizeof_char, ?Z.mul_1_r in *; first [ lia | congruence ])." % (T, pre, UND))
    lemmas.append((n, "Lemma proof_of_%s : %s.\nProof.%s\nQed.\nPrint Assumptions proof_of_%s.\n" % (T, T, tacs, T)))

ph = open(ph_f).read().replace("@NS@", ns)
parts = [[] for _ in range(nparts)]
for i, (n, txt) in enumerate(lemmas):
    parts[i % nparts].append((n, txt))
for k, p in enumerate(parts):
    open("%s/Part%02d.v" % (out, k), "w").write(ph + "\n" + preamble + "\n" + "\n".join(t for _, t in p))
ch = open(ch_f).read().replace("@NS@", ns)
body = "".join("Definition proof_of_%s%s := Part%02d.proof_of_%s%s.\n" % (P, n, k, P, n) for k, p in enumerate(parts) for n, _ in p)
open(out + "/Checked.v", "w").write(
    "".join("From PreluAvxParts Require Part%02d.\n" % k for k in range(nparts)) + ch + body + "End Checked_flat.\n")
open(out + "/names.txt", "w").write("\n".join(n for n, _ in lemmas) + "\n")
print(len(names), "VCs;", len(hand_names), "hand proofs;", nparts, "parts")
