#!/usr/bin/env python3
"""Deterministic per-witness proof-script generator for the QCP goal file of the f32-vsigmoid RVV unit.

usage: genbody.py <kernel_goal.v> <stem> <namespace> <outdir> [chunk=6]
Writes <outdir>/c000.v ... (each: header + tactic prelude + `Lemma proof_of_<wit>` for up to <chunk> witnesses) and
<outdir>/Final.v (`Module Checked : <ns>.kernel_goal.VC_Correct` instantiation + Print Assumptions of every field).
The scripts are NOT trusted: Coq re-checks every lemma against the freshly generated goal file."""
import re, sys, os

PRE = r'''Ltac gen_lists := repeat (match goal with |- context [UIntArray.full _ _ ?l] => assert_fails (is_var l); let v := fresh "gl" in generalize l; intro v end).
Ltac kvsl := match goal with H : vsetvl_rel _ _ _ |- _ => unfold vsetvl_rel in H; destruct H as [H|[H|H]]; lia end.
Ltac lane_chain := intros j Hj; autorewrite with znth; rewrite ?Z.add_0_r; unfold rvv_lane; reflexivity.
Ltac kzl := try (match goal with Ah : list fp32 |- _ => pose proof (Zlength_nonneg Ah); lia end).
Ltac ksh := try (repeat rewrite Z.shiftr_div_pow2 in * by lia; change (2 ^ 2) with 4 in *; try rewrite sizeof_float in *; Z.to_euclidean_division_equations; lia).
Ltac ksub := match goal with H : ?k = _ |- FloatArray.full _ _ (sublist ?k _ _) |-- _ => rewrite H; entailer! end.
Ltac usp := try (unfold Model.UndefStructPredvfloat32m2_t, Model.UndefStructPredvuint32m2_t, Model.UndefStructPredvint32m2_t, Model.UndefStructPredvbool16_t; csimpl; entailer!).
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
Require Import SigLanes.LaneBase SigLanes.RvvLanes SigLanes.RvvLists SigLanes.SigmoidLanes SigLanes.Vsetvl SigLanes.SigmSpec SigLanes.Consts SigLanes.Chain SigLanes.ArrayFacts.
Require Import @NS@.Model.
Local Open Scope sac.
From VsigRvv Require Import vsig_array_strategy_goal.
From VsigRvv Require Import vsig_array_strategy_proof.
Require Import @NS@.kernel_goal.

'''


def witnesses(goal, stem):
    defs = re.findall(r'^Definition %s_(\S+) :=(.*?)(?=^Definition |\Z)' % re.escape(stem), goal, re.S | re.M)
    return [n for n, _ in defs if 'split_goal' not in n], dict(defs)


def lemmas(goal, stem):
    names, body = witnesses(goal, stem)
    out = []

    def lem(n, proof):
        out.append('Lemma proof_of_%s_%s : %s_%s.\nProof.\n%s\nQed.\n' % (stem, n, stem, n, proof))

    def U(n):
        return 'unfold %s_%s' % (stem, n)

    for n in names:
        b = body[n]
        disj = '\\/' in b
        if n.startswith('safety_wit_'):
            lem(n, '  %s; intros; gen_lists; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_float; lia).' % U(n))
        elif n == 'entail_wit_1':
            lem(n, r'''  %s; right; intros.
      entailer!.
      - subst k_2 input.
        replace (Z.shiftr batch_pre 2 - (batch - retval_2)) with ((Z.shiftr batch_pre 2 - batch) + retval_2) by lia.
        apply (input_advance input_pre (Z.shiftr batch_pre 2 - batch) retval_2 batch (Z.shiftr batch_pre 2) A).
        all: lia.
      - replace (Z.shiftr batch_pre 2 - (batch - retval_2)) with ((Z.shiftr batch_pre 2 - batch) + retval_2) by lia.
        apply chain_pure; try lia.
        lane_chain.''' % U(n))
        elif n == 'entail_wit_2':
            lem(n, r'''  %s; right; intros.
      entailer!.
      apply chunk_ext; try lia.
      - rewrite Zlength_sublist; lia.
      - lane_chain.''' % U(n))
        elif n == 'return_wit_1':
            lem(n, r'''  %s; left; intros.
      assert (Hb : batch = 0) by lia. subst batch.
      rewrite ?Z.sub_0_r in PreH4. assert (Hk : k = Z.shiftr batch_pre 2) by lia. subst k.
      rewrite !Z.sub_0_r.
      rewrite (sublist_self A (Z.shiftr batch_pre 2)) by lia.
      assert (Hn : sublist (Z.shiftr batch_pre 2) (Z.shiftr batch_pre 2) A = nil).
      { apply Zlength_nil_inv. rewrite Zlength_sublist; lia. }
      rewrite Hn.
      rewrite FloatArray.full_empty.
      rewrite FloatArray.undef_full_empty.
      entailer!.''' % U(n))
        elif n.endswith('_pure'):
            pre = 'right; ' if disj else ''
            lem(n, '  %s; %sintros; gen_lists; entailer!. all: try kvsl. all: kzl. all: ksh.' % (U(n), pre))
        elif n.endswith('_aux'):
            continue
        else:
            if n + '_aux' in body:
                lem(n, '  %s; intros _; unfold %s_%s_aux; intros; gen_lists; entailer!.\n  all: try kvsl.\n  all: kzl. all: ksh.\n  all: usp.\n  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).\n  all: try apply UIntArray.full_to_undef_full.\n  all: try ksub.' % (U(n), stem, n))
            else:
                lem(n, '  %s; intros; gen_lists; entailer!.\n  all: try kvsl.\n  all: kzl. all: ksh.\n  all: usp.\n  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).\n  all: try apply UIntArray.full_to_undef_full.\n  all: try ksub.' % U(n))

    return names, out


STRAT_FIELDS = ['vsig_array_strategy%d_correctness' % n for n in (1, 3, 4, 6, 10, 11, 2, 5, 9, 7, 8)]


def final_text(goal, stem, ns, chunk_files):
    """Module instantiation of VC_Correct by the chunk lemmas + Print Assumptions of every field."""
    fields = re.findall(r'^\s*Axiom (proof_of_\S+) : (\S+)\.', goal[goal.index('Module Type VC_Correct'):], re.M)
    mods = [c[:-2] for c in chunk_files]
    # chunk file -> lemma names it defines
    t = ['Require Import %s.kernel_goal.' % ns]
    t += ['Require %s.%s.' % (ns, m) for m in mods]
    t.append('Require VsigRvv.vsig_array_strategy_proof.')
    return t, fields


def main():
    goal_path, stem, ns, outdir = sys.argv[1:5]
    chunk = int(sys.argv[5]) if len(sys.argv) > 5 else 6
    goal = open(goal_path).read()
    names, lems = lemmas(goal, stem)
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
    t, fields = final_text(goal, stem, ns, files)
    missing = [n for n, _ in fields if n not in owner]
    assert not missing, 'VC_Correct fields without a generated proof: %s' % missing[:5]
    extra = sorted(set(owner) - {n for n, _ in fields})
    assert not extra, 'generated proofs for non-fields: %s' % extra[:5]
    t.append('Module Checked : %s.kernel_goal.VC_Correct.' % ns)
    t.append('  Include VsigRvv.vsig_array_strategy_proof.')
    for n, ty in fields:
        t.append('  Definition %s : %s := %s.%s.%s.' % (n, ty, ns, owner[n], n))
    t.append('End Checked.')
    for n, _ in fields:
        t.append('Print Assumptions Checked.%s.' % n)
    for n in STRAT_FIELDS:
        t.append('Print Assumptions Checked.%s.' % n)
    with open(os.path.join(outdir, 'Final.v'), 'w') as f:
        f.write('\n'.join(t) + '\n')
    print('witnesses', len(fields), 'chunks', len(files))


if __name__ == '__main__':
    main()
