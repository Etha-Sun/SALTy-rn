#!/usr/bin/env python3
"""dev: generate Witness.v, the non-emptiness proof of the Require of spec.c::equivalent.
usage: gen_witness.py <bridge flat_goal.v> <spec.c> <VLEN bytes N> <out.v>
The statement is read off QCP's own initial verification condition (`equivalent_partial_solve_wit_1_aux`, whose hypotheses are exactly
QCP's reading of the Require); the proof builds a concrete memory (every byte 0) and shows each separating-conjunct on its own address
range.  Layout: the byte arrays / stores in the order of the Require, ending at params_pre; the eight 4-byte params fields at params_pre."""
import re
import sys

goal, spec, N, out = sys.argv[1:5]
g = open(goal).read()
spec = open(spec).read()
i = g.index("Definition equivalent_partial_solve_wit_1_aux")
body = g[i:g.index("\n.\n", i)]


def groups(text, pos):
    res = []
    while True:
        while text[pos].isspace():
            pos += 1
        if text[pos] != "(":
            return res, pos
        d, b = 0, pos
        while True:
            d += (text[pos] == "(") - (text[pos] == ")")
            pos += 1
            if d == 0:
                break
        res.append(text[b + 1:pos - 1])


bs, pos = groups(body, body.index("forall") + 6)
assert body[pos] == ","
lhs = body[pos + 1:body.index("|--")]
binders = [b for b in bs if not b.startswith("PreH")]
pre = [b.split(":", 1)[1].strip() for b in bs if b.startswith("PreH")]
atoms = [re.sub(r"\s+", " ", l.strip().lstrip("*").strip()) for l in lhs.splitlines() if l.strip()]
params_atoms = [a for a in atoms if a.startswith("((&((params_pre)")]
arr_atoms = [a for a in atoms if not a.startswith("((&((params_pre)")]
assert all(a.startswith(("(UCharArray.full", "(UCharArray.undef_full", "(input_b_pre # UChar", "((input_b_pre) # UChar")) for a in arr_atoms), arr_atoms
fields = re.findall(r"^\s*(?:int32_t|float)\s+(\w+);", spec[spec.index("union xnn_qs8_vprelu_scalar_params"):spec.index("} scalar;")], re.M)
assert [re.search(r'\.ₛ "(\w+)"', a).group(1) for a in params_atoms] == fields, (fields, params_atoms)
addr = lambda a: re.match(r"^\(\((&\(.*?\))\) # ", a).group(1)
layout = " /\\\n    ".join("(%s) = params_pre + %d" % (addr(a), 4 * k) for k, a in enumerate(params_atoms))
names = [b.split(":")[0].strip() for b in binders]
ex = " ".join("(%s: %s)" % (b.split(":", 1)[0].strip(), b.split(":", 1)[1].strip()) for b in binders if not b.startswith("params_pre"))
stmt = ("Definition equivalent_pre_satisfiable : Prop :=\n  forall (params_pre : Z),\n    params_pre mod 4 = 0 -> 64 <= params_pre -> params_pre <= 4294967296 ->\n"
        "    %s ->\n  exists %s (s : model),\n    %s /\\\n    (%s) s.\n") % (layout, ex, " /\\\n    ".join(pre), "\n     ** ".join(arr_atoms + params_atoms))
# sizes at batch = 1
sizes = []
for a in arr_atoms:
    if "batch_pre + 16" in a:
        sizes.append(17)
    elif "batch_pre" in a:
        sizes.append(1)
    else:
        sizes.append(1)
tot = sum(sizes)
starts, c = [], 0
for s in sizes:
    starts.append(c)
    c += s
off = lambda x: "p - %d" % (tot - x) if tot - x > 0 else "p"
ptr = {}
for a, st in zip(arr_atoms, starts):
    m = re.search(r"\((?:UCharArray\.(?:full|undef_full) )?(\w+_pre)", a)
    ptr[m.group(1)] = "(%s)" % off(st)
vals = []
for n in names:
    if n == "params_pre":
        continue
    if n in ptr:
        vals.append(ptr[n])
    elif n == "batch_pre":
        vals.append("1")
    elif n == "vf":
        vals.append("(fun a => Z.min a %s)" % N)
    elif n in ("A", "B"):
        vals.append("(repeat 0 17)")
    elif n in ("pm", "nm", "rpm"):
        vals.append("zf")
    else:
        vals.append("0")
# one witness per atom (right to left)
steps = []
bounds = [off(st) for st in starts] + ["p"]
allatoms = arr_atoms + params_atoms
nb = len(allatoms)
his = [("p - %d" % (tot - (st + sz)) if tot - (st + sz) > 0 else "p") for st, sz in zip(starts, sizes)] + ["p + %d" % (4 * (k + 1)) for k in range(len(params_atoms))]
for k in range(nb - 1, 0, -1):
    steps.append("  eapply sepcon_rng with (mid := %s); [lia|lia| | wsolve ].\n" % his[k - 1])
proof_steps = "".join(steps)
pure_n = len(pre)
npre = 1 + len(pre)  # pure conjuncts of the statement (layout excluded)
conj = "(conj _ " * (len(pre) - 1) + "_" + ")" * (len(pre) - 1)
# the existential statement is  exists vars s, pure1 /\ ... /\ pureK /\ spatial s
body_ref = "refine (conj _ (" * 0
hdr = open(__file__.replace("gen_witness.py", "witness_hdr.v")).read()
helpers = open(__file__.replace("gen_witness.py", "witness_helpers.v")).read()
proof = ("Theorem equivalent_pre_nonempty : equivalent_pre_satisfiable.\nProof.\n  intros p Hp4 Hp64 Hp32 Hlay.\n"
         "  destruct Hlay as (%s).\n  rewrite Z.add_0_r in L0.\n"
         "  exists %s, (stt M0 (p - %d) (p + %d)).\n"
         "  repeat apply conj.\n"
         "  1-%d: first [ (apply vsl_min; lia) | (unfold INT_MIN, INT_MAX, INT64_MAX; simpl; lia) | lia | (vm_compute; reflexivity) ].\n"
         "  rewrite %s.\n"
         "  assert (HAM : addr_max_unsigned = 18446744073709551615) by (vm_compute; reflexivity).\n%s  wsolve.\nQed.\n") % (
    " & ".join("L%d" % k for k in range(len(params_atoms))), ", ".join(vals), tot, 4 * len(params_atoms), len(pre),
    ", ".join("L%d" % k for k in range(len(params_atoms))), proof_steps)
open(out, "w").write(hdr + "\n" + stmt + "\n" + helpers + "\n" + proof +
                     "\nDefinition witness_check : equivalent_pre_satisfiable := equivalent_pre_nonempty.\nPrint Assumptions witness_check.\n")
print("witness:", len(pre), "pure conjuncts,", len(arr_atoms), "array atoms,", len(params_atoms), "params fields,", tot, "bytes below params")
