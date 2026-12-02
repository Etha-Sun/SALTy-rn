#!/usr/bin/env python3
"""Generate lib/hvx/strategies/{hvx_array_def.h, hvx_array.strategies, hvx_array_strategy_proof.v} (deterministic; v1.7.0, W35).
usage: gen_strategies.py <outdir>
QCP strategy rules that convert between the plain array resources and the `mixed_full` window used by the VEKTO_HVX_LOAD_MIXED load contracts
(same scheme as neon/strategies, v1.6): all cells defined (full <-> mixed_full with hvx_some_all) and prefix form (m defined cells followed by u
undefined cells <-> mixed_full with hvx_some_pre), for UCharArray (uint8_t) and CharArray (int8_t); plus the zero-length undef_full erasure.
Soundness of every rule is a compiled Coq proof (hvx_array_strategy_proof.v); check_hvx.py regenerates this directory and compares."""
import sys, os

DEF = '''/*@ Import Coq Require Import HvxLib.HvxExt */
/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion) (UCharArray::undef_full : Z -> Z -> Assertion)
               (UCharArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
               (CharArray::full : Z -> Z -> list Z -> Assertion) (CharArray::undef_full : Z -> Z -> Assertion)
               (CharArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
               (hvx_some_all : list Z -> list (option Z)) (hvx_some_pre : list Z -> Z -> list (option Z)) */
'''

# (array predicate, C element type used in pointer_offset, Coq module for lemmas, sizeA module)
TYPES = [('UCharArray', 'unsigned char', 'UCharArray', 'StoreUCharAsElement'), ('CharArray', 'char', 'CharArray', 'StoreCharAsElement')]


def rules():
    out = ['#include "hvx_array_def.h"', '']
    i = 1
    for P, cty, _, _ in TYPES:
        out.append('/* %s: a zero-length undefined array is empty */' % P)
        out += ['id : %d' % i, 'priority : core(1)', 'right : %s::undef_full(?p, ?n) at 0' % P, 'check : infer(n == 0);', 'action : right_erase(0);', '']
        i += 1
        out.append('/* %s: all cells defined <-> mixed_full (hvx_some_all) */' % P)
        out += ['id : %d' % i, 'priority : core(1)', 'left : %s::full(?p, ?n, ?l) at 0' % P, 'right : %s::mixed_full(p, n, ?s) at 1' % P,
                'action : left_erase(0);', '         right_erase(1);', '         right_add(s == hvx_some_all(l));', '']
        i += 1
        out += ['id : %d' % i, 'priority : core(1)', 'left : %s::mixed_full(?p, ?n, ?s) at 0' % P, 'right : %s::full(p, n, ?l) at 1' % P,
                'action : left_erase(0);', '         right_erase(1);', '         right_add(s == hvx_some_all(l));', '']
        i += 1
        out.append('/* %s: prefix form (m defined cells, u undefined cells) <-> mixed_full (hvx_some_pre) */' % P)
        out += ['id : %d' % i, 'priority : core(1)', 'left : %s::full(?p, ?m, ?l) at 0' % P,
                '       %s::undef_full(pointer_offset(p, m, %s), ?u) at 1' % (P, cty), 'right : %s::mixed_full(p, ?n, ?s) at 2' % P,
                'check : infer(0 <= u);', 'action : left_erase(1);', '         left_erase(0);', '         right_erase(2);',
                '         right_add(s == hvx_some_pre(l, u));', '         right_add(n == m + u);', '']
        i += 1
        out += ['id : %d' % i, 'priority : core(1)', 'left : %s::mixed_full(?p, ?n, ?s) at 0' % P, 'right : %s::full(p, ?m, ?l) at 1' % P,
                '        %s::undef_full(pointer_offset(p, m, %s), ?u) at 2' % (P, cty), 'check : infer(0 <= u);', 'action : left_erase(0);',
                '         right_erase(2);', '         right_erase(1);', '         right_add(s == hvx_some_pre(l, u));', '         right_add(n == m + u);', '']
        i += 1
    return '\n'.join(out)


PROOF_HEAD = '''From Coq Require Import ZArith List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From hvx_array Require Import hvx_array_strategy_goal.
From HvxLib Require Import HvxExt.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

'''


def proof():
    out = [PROOF_HEAD]
    i = 1
    for P, cty, M, S in TYPES:
        out.append('''(* %(P)s: a zero-length undefined array is empty (QCP library lemma %(P)s.undef_full_empty) *)
Lemma hvx_array_strategy%(a)d_correctness : hvx_array_strategy%(a)d.
Proof.
  pre_process_default. subst n. rewrite %(P)s.undef_full_empty. entailer!.
Qed.

Lemma hvx_array_strategy%(b)d_correctness : hvx_array_strategy%(b)d.
Proof.
  pre_process_default. Intros. subst s. sep_apply %(P)s.full_to_mixed_full. entailer!.
Qed.

Lemma hvx_array_strategy%(c)d_correctness : hvx_array_strategy%(c)d.
Proof.
  pre_process_default. Intros. subst s. sep_apply %(P)s.mixed_full_to_full. entailer!.
Qed.

Lemma hvx_array_strategy%(d)d_correctness : hvx_array_strategy%(d)d.
Proof.
  pre_process_default. Intros. subst s n.
  prop_apply %(P)s.full_Zlength. Intros.
  sep_apply %(P)s.full_to_mixed_full.
  sep_apply %(P)s.undef_full_to_mixed_full.
  pose proof (%(P)s.mixed_full_merge_to_mixed_full p m (m + u) (map (@Some Z) l) (repeat (@None Z) (Z.to_nat u))) as H1.
  replace (m + u - m) with u in H1 by lia.
  pose proof (Zlength_nonneg l) as Hnn.
  assert (H2 : 0 <= m <= m + u) by lia. specialize (H1 H2).
  unfold hvx_some_pre. unfold %(S)s.sizeA in H1. sep_apply H1. entailer!.
Qed.

Lemma hvx_array_strategy%(e)d_correctness : hvx_array_strategy%(e)d.
Proof.
  pre_process_default. Intros. subst s n.
  prop_apply %(P)s.mixed_full_Zlength. Intros.
  rewrite Zlength_hvx_some_pre in H0 by lia.
  assert (Hl : Zlength l = m) by lia.
  pose proof (Zlength_nonneg l) as Hnn.
  assert (HB : Zlength (repeat (@None Z) (Z.to_nat u)) = u) by (rewrite Zlength_correct, repeat_length; lia).
  assert (HA : Zlength (map (@Some Z) l) = m) by (rewrite Zlength_correct, length_map, <- Zlength_correct; lia).
  pose proof (%(P)s.mixed_full_split_to_mixed_full p m (m + u) (hvx_some_pre l u)) as H1.
  assert (H2 : 0 <= m <= m + u) by lia. specialize (H1 H2).
  assert (E1 : sublist 0 m (hvx_some_pre l u) = map (@Some Z) l).
  { unfold hvx_some_pre. rewrite sublist_split_app_l by lia. apply sublist_self. lia. }
  assert (E2 : sublist m (m + u) (hvx_some_pre l u) = repeat (@None Z) (Z.to_nat u)).
  { unfold hvx_some_pre. rewrite (sublist_split_app_r m (m + u) m) by lia.
    replace (m - m) with 0 by lia. replace (m + u - m) with u by lia. apply sublist_self. lia. }
  rewrite E1, E2 in H1. replace (m + u - m) with u in H1 by lia.
  sep_apply H1.
  sep_apply (%(P)s.mixed_full_to_full p m l).
  sep_apply (%(P)s.mixed_full_to_undef_full (p + m * %(S)s.sizeA) u (repeat (@None Z) (Z.to_nat u))).
  unfold %(S)s.sizeA. entailer!.
Qed.
''' % dict(P=P, S=S, a=i, b=i + 1, c=i + 2, d=i + 3, e=i + 4))
        i += 5
    return '\n'.join(out)


def main():
    d = sys.argv[1]
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, 'hvx_array_def.h'), 'w').write(DEF)
    open(os.path.join(d, 'hvx_array.strategies'), 'w').write(rules())
    open(os.path.join(d, 'hvx_array_strategy_proof.v'), 'w').write(proof())


main()
