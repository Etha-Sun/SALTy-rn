#!/usr/bin/env python3
"""usage: gen_x86_expand.py <unit_goal.v> <out AvxExpand.v>

QCP prints the symbolic value of one 8-lane vector (the let-chain of the kernel body inlined) in every store
assertion of the goal.  This extracts the first such expression, abstracts the two inputs of the chain (the loaded
8-lane list -> X, the 4-lane upper-half witness -> T) and emits
    Lemma chain_expand : forall T X, <expression> = avx_chain T X.   Proof: reflexivity
so that every later rewrite of the chain is justified by a type-checked equation against the shared definition
avx_chain (AvxChain.v), not by trust in this script.  The script fails if the expression is not of the expected shape."""
import re, sys


def bal(s, i):
    d = 0
    for j in range(i, len(s)):
        if s[j] == '(':
            d += 1
        elif s[j] == ')':
            d -= 1
            if d == 0:
                return j + 1
    sys.exit('gen_x86_expand: unbalanced parentheses')


HDR = '''(* Expanded form of the per-vector chain exactly as QCP's symbolic execution prints it (let-bindings inlined),
   proved equal to the shared definition avx_chain.  GENERATED from the unit goal by proof/lib/gen_x86_expand.py;
   reflexivity is the whole proof. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From SigLanes Require Import LaneBase AvxLanes AvxLists SigmoidLanes SigmSpec AvxChain.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list.

Lemma chain_expand : forall (T X : list Z),
  %s = avx_chain T X.
Proof. intros. reflexivity. Qed.
'''


def main():
    g = open(sys.argv[1]).read()
    m = re.search(r'avx_storeu256_list ', g)
    if not m:
        sys.exit('gen_x86_expand: no avx_storeu256_list in the goal')
    i = m.end()
    t = g[i:bal(g, i)]
    out, p, n = '', 0, 0
    while True:
        m2 = re.search(r'\(avx_loadu256_list ', t[p:])
        if not m2:
            out += t[p:]
            break
        a = p + m2.start()
        b = bal(t, a)
        out += t[p:a] + 'X'
        p = b
        n += 1
    k = out.index('(avx_insertf128_hi_list ((app ')
    j = k + len('(avx_insertf128_hi_list ((app ')
    j = bal(out, j)
    mt = re.match(r'\s*\((\w+)\)\)\)', out[j:])
    if not mt:
        sys.exit('gen_x86_expand: upper-half witness not found at the expected position: %r' % out[j:j + 40])
    v = mt.group(1)
    if v != 'T':
        if re.search(r'\bT\b', out):
            sys.exit('gen_x86_expand: name T already used in the expression')
        out = re.sub(r'\(%s\)' % re.escape(v), '(T)', out)
    if 'X' not in out or not re.search(r'\(T\)', out) or re.search(r'\b%s\b' % re.escape(v), out) and v != 'T':
        sys.exit('gen_x86_expand: abstraction failed')
    open(sys.argv[2], 'w').write(HDR % out)
    print('gen_x86_expand: %d loadu256 leaves abstracted, %d characters' % (n, len(out)))


if __name__ == '__main__':
    main()
