#!/usr/bin/env python3
"""Deterministic per-witness proof-script generator for the QCP goal file of the f32-vsigmoid x86 (AVX) unit.

usage: genx86.py <unit_goal.v> <stem> <namespace> <tacdir> <outdir> [chunk=12]
Writes <outdir>/c000.v ... (each: header + tactic prelude + `Lemma proof_of_<wit>` for up to <chunk> witnesses) and
<outdir>/Final.v (`Module Checked : <ns>.unit_goal.VC_Correct` instantiation + Print Assumptions of every field).
Witness classes: safety / partial_solve  -> generic tactic (GEN_TAC);
                 entail_wit_1..5          -> <tacdir>/entail{1..5}.tac (init, u16 back-edge, u16 exit, u8 back-edge, tail dispatch);
                 entail_wit_{6..11}_*     -> <tacdir>/tail.tac;   return_wit_1..7 -> ret_tail.tac;   return_wit_8 -> ret_exit.tac.
The scripts are NOT trusted: Coq re-checks every lemma against the freshly generated goal file."""
import os, re, sys

PRE = r'''Ltac gen_lists := repeat (match goal with |- context [UIntArray.full _ _ ?l] => assert_fails (is_var l); let v := fresh "gl" in generalize l; intro v end).
Ltac kzl := try (match goal with Ah : list fp32 |- _ => pose proof (Zlength_nonneg Ah); lia end).
Ltac ksh := try (repeat rewrite Z.shiftr_div_pow2 in * by lia; change (2 ^ 2) with 4 in *; try rewrite sizeof_float in *; Z.to_euclidean_division_equations; lia).
Ltac ksr b r := match goal with H : b = _, H2 : r = _ |- _ => let Hs := fresh "Hsr" in assert (Hs : Z.shiftr b 2 = r) by (rewrite H, H2; reflexivity); rewrite ?Hs in *; try rewrite (avx_mask_prefix r) in * by lia end.
Ltac usp := try (unfold Model.UndefStructPred__m256, Model.UndefStructPred__m256i, Model.UndefStructPred__m128, Model.UndefStructPred__m128i, Model.UndefStructPred__m64; csimpl; entailer!).
Ltac mtv := try (match goal with |- context [IntArray.full ?x 14 ?l] => prop_apply (mt_valid_at x l 0 ltac:(lia)); Intros; prop_apply (mt_valid_at x l 13 ltac:(lia)); Intros end).
Ltac ksplit := match goal with |- FloatArray.full ?p ?r ?l |-- FloatArray.full ?p ?m (sublist 0 ?m ?l) ** FloatArray.full ?q (?r - ?m) (sublist ?m ?r ?l) => replace q with (p + m * sizeof(FLOAT)) by (repeat rewrite sizeof_float; lia); apply (FloatArray.full_split_to_full p m r l); repeat rewrite sizeof_float in *; lia end.
Ltac ksz := try (repeat rewrite sizeof_float in *; lia).
Ltac kland := try (repeat (match goal with Hb : ?b = _ |- _ => is_var b; subst b end); repeat rewrite sizeof_float in *; cbn in *; lia).
Ltac kundef := try (match goal with |- FloatArray.undef_full ?p ?r |-- FloatArray.undef_full ?p ?n => replace n with r by (repeat rewrite sizeof_float in *; lia); entailer! end).
Ltac kptr := try (match goal with |- FloatArray.undef_full ?p ?n |-- FloatArray.undef_full ?q ?n => replace q with p by (repeat rewrite sizeof_float; lia); entailer! end).
Ltac kmt := try (repeat rewrite sizeof_int in *; try rewrite am64' in *; unfold unsigned_last_nbits; try (change (2 ^ 64) with 18446744073709551616 in *); repeat rewrite Z.shiftr_div_pow2 in * by lia; change (2 ^ 2) with 4 in *; Z.to_euclidean_division_equations; lia).
Ltac zlen := first [ lia | (rewrite Zlength_sublist; [ zlen | zlen ]) ].
Ltac chunkrw := repeat rewrite chain_expand; repeat (match goal with |- context [avx_storeu256_list (avx_chain ?T (avx_loadu256_list ?S))] =>
   rewrite (chunk_store_u T S) by zlen end).
'''

HEADER = r'''Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import SigLanes.LaneBase SigLanes.AvxLanes SigLanes.AvxLists SigLanes.SigmoidLanes SigLanes.SigmSpec SigLanes.Consts SigLanes.Chain SigLanes.ArrayFacts SigLanes.AvxChain SigLanes.AvxLoop SigLanes.AvxRet SigLanes.AvxExpand.
Require Import VsigAvx.Model.
Local Open Scope sac.
From vsig_avx Require Import vsig_avx_array_strategy_goal.
From vsig_avx Require Import vsig_avx_array_strategy_proof.
Require Import @NS@.unit_goal.

'''

GEN_TAC = '''  all: try kzl. all: ksh.
  all: usp.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
  all: try apply UIntArray.full_to_undef_full.
  all: try ksplit.
  all: try kundef.
  all: try kptr.
  all: ksz.
  all: kland.
  all: kmt.'''

STRAT_FIELDS = [12, 13, 1, 3, 4, 6, 10, 11, 2, 5, 9, 7, 8]


def witnesses(goal, stem):
    defs = re.findall(r'^Definition %s_(\S+) :=(.*?)(?=^Definition |\Z)' % re.escape(stem), goal, re.S | re.M)
    return [n for n, _ in defs if 'split_goal' not in n], dict(defs)


def lemmas(goal, stem, tacdir):
    names, body = witnesses(goal, stem)
    tac = {f[:-4]: open(os.path.join(tacdir, f)).read().rstrip('\n') for f in os.listdir(tacdir) if f.endswith('.tac')}
    out = []

    def lem(n, proof):
        out.append('Lemma proof_of_%s_%s : %s_%s.\nProof.\n%s\nQed.\n' % (stem, n, stem, n, proof))

    for n in names:
        S = stem
        disj = '\\/' in body[n]
        U = 'unfold %s_%s' % (S, n)
        m = re.match(r'entail_wit_(\d+)(_\d+)?$', n)
        if n.endswith('_aux'):
            continue
        if m and m.group(2) is None and 1 <= int(m.group(1)) <= 5:
            lem(n, tac['entail%s' % m.group(1)].replace('@W@', '%s_%s' % (S, n)))
        elif m and m.group(2) is not None and 6 <= int(m.group(1)) <= 11:
            lem(n, tac['tail'].replace('@W@', '%s_%s' % (S, n)))
        elif re.match(r'return_wit_[1-7]$', n):
            lem(n, tac['ret_tail'].replace('@W@', '%s_%s' % (S, n)))
        elif n == 'return_wit_8':
            lem(n, tac['ret_exit'].replace('@W@', '%s_%s' % (S, n)))
        elif n.startswith('safety_wit_'):
            lem(n, '  %s; intros; gen_lists; mtv; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_float; lia). all: ksz. all: kland.' % U)
        elif n.endswith('_pure'):
            pre = 'right; ' if disj else ''
            lem(n, '  %s; %sintros; gen_lists; mtv; entailer!. all: kzl. all: ksh. all: kmt.' % (U, pre))
        elif n.startswith('partial_solve_wit_'):
            if n + '_aux' in body:
                lem(n, '  %s; intros _; unfold %s_%s_aux; intros; try ksr batch r; gen_lists; mtv; entailer!.\n%s' % (U, S, n, GEN_TAC))
            else:
                lem(n, '  %s; intros; gen_lists; mtv; entailer!.\n%s' % (U, GEN_TAC))
        else:
            sys.exit('genx86: witness %s has no proof recipe' % n)
    return names, out


def main():
    goal_path, stem, ns, tacdir, outdir = sys.argv[1:6]
    chunk = int(sys.argv[6]) if len(sys.argv) > 6 else 12
    goal = open(goal_path).read()
    names, lems = lemmas(goal, stem, tacdir)
    os.makedirs(outdir, exist_ok=True)
    head = HEADER.replace('@NS@', ns) + PRE + '\n'
    owner, files = {}, []
    for c in range(0, len(lems), chunk):
        name = 'c%03d' % (c // chunk)
        group = lems[c:c + chunk]
        for l in group:
            owner[re.match(r'Lemma (proof_of_\S+) :', l).group(1)] = name
        with open(os.path.join(outdir, name + '.v'), 'w') as f:
            f.write(head + '\n'.join(group))
        files.append(name + '.v')
    fields = re.findall(r'^\s*Axiom (proof_of_\S+) : (\S+)\.', goal[goal.index('Module Type VC_Correct'):], re.M)
    missing = [n for n, _ in fields if n not in owner]
    assert not missing, 'VC_Correct fields without a generated proof: %s' % missing[:5]
    extra = sorted(set(owner) - {n for n, _ in fields})
    assert not extra, 'generated proofs for non-fields: %s' % extra[:5]
    t = ['Require Import %s.unit_goal.' % ns]
    t += ['Require %s.%s.' % (ns, c[:-2]) for c in files]
    t.append('Require vsig_avx.vsig_avx_array_strategy_proof.')
    t.append('Module Checked : %s.unit_goal.VC_Correct.' % ns)
    t.append('  Include vsig_avx.vsig_avx_array_strategy_proof.')
    for n, ty in fields:
        t.append('  Definition %s : %s := %s.%s.%s.' % (n, ty, ns, owner[n], n))
    t.append('End Checked.')
    for n, _ in fields:
        t.append('Print Assumptions Checked.%s.' % n)
    for n in STRAT_FIELDS:
        t.append('Print Assumptions Checked.vsig_avx_array_strategy%d_correctness.' % n)
    with open(os.path.join(outdir, 'Final.v'), 'w') as f:
        f.write('\n'.join(t) + '\n')
    print('witnesses', len(fields), 'chunks', len(files))


if __name__ == '__main__':
    main()
