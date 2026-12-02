#!/usr/bin/env python3
"""Generate the non-emptiness statement of spec.c::equivalent's Require from the QCP-generated initial verification condition.
usage: witness_stmt.py <flat_goal.v> <spec.c> <out.v>
The statement is read off `equivalent_partial_solve_wit_1_aux` (its hypotheses are exactly QCP's reading of the Require): every
PreH hypothesis becomes a conjunct, the CharArray atoms and the params-field stores become the spatial part (the local-variable
cells of the function frame are not part of the Require).  The address of each params field is an uninterpreted QCP parameter
(eval_addr_expr), so the statement is relative to the C struct layout of the params union: field k of the scalar struct is at
params_pre + 4*k (all fields are 4 bytes), and params_pre is any aligned address that leaves room for the arrays below it."""
import re
import sys

goal, spec, out = sys.argv[1:4]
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
spatial = [a for a in atoms if a.startswith("(CharArray.full") or a.startswith("((&((params_pre)")]
assert len(spatial) + len([a for a in atoms if a.startswith("((( &(")]) == len(atoms), atoms
fields = re.findall(r"^\s*(?:int32_t|float)\s+(\w+);", spec[spec.index("union xnn_qs8_vprelu_scalar_params"):spec.index("} scalar;")], re.M)
off = {f: 4 * k for k, f in enumerate(fields)}
stores = [a for a in spatial if a.startswith("((&")]
assert [re.search(r'\.ₛ "(\w+)"', a).group(1) for a in stores] == fields, (fields, stores)
addr = lambda a: re.match(r"^\(\((&\(.*?\))\) # ", a).group(1)
layout = " /\\\n    ".join("(%s) = params_pre + %d" % (addr(a), off[f]) for a, f in zip(stores, fields))
var_names = [b.split(":")[0] for b in binders if not b.startswith("params_pre")]
ex = " ".join("(%s: %s)" % (b.split(":", 1)[0].strip(), b.split(":", 1)[1].strip()) for b in binders if not b.startswith("params_pre"))
txt = ("Definition equivalent_pre_satisfiable : Prop :=\n"
       "  forall (params_pre : Z),\n"
       "    params_pre mod 4 = 0 -> 64 <= params_pre -> params_pre <= 4294967296 ->\n"
       "    %s ->\n"
       "  exists %s (s : model),\n"
       "    %s /\\\n"
       "    (%s) s.\n") % (layout, ex, " /\\\n    ".join(pre), "\n     ** ".join(spatial))
open(out, "w").write(txt)
print("witness statement:", len(pre), "pure conjuncts,", len(spatial), "spatial atoms,", len(fields), "params fields")
