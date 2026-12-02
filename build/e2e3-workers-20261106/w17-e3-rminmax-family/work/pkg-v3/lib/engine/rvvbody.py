"""Deterministic generator of kernel.body.v (Coq proofs of every QCP obligation of an RVV kernel unit), the per-VLEN
Model.v and header.v of the s8/u8 rmin/rmax/rminmax packages.  The obligations are enumerated from the QCP goal file;
the tactics are generic except for entail_wit_1/2 and return_wit_1 (loop-invariant establishment, preservation, exit)."""
import re

PRE = r'''Ltac kvsl := match goal with H : vsetvl_rel _ _ _ |- _ => unfold vsetvl_rel in H; destruct H as [H|[H|H]]; lia end.
Ltac ksub := match goal with |- _ |-- @ARR@.full _ ?n (sublist (Zlength ?A - ?n) (Zlength ?A) ?A) => match goal with H : Zlength A = ?bp, H2 : ?k = ?bp - n |- _ => rewrite H; replace (bp - n) with k by lia; entailer! end end.
'''

# ---- hand proofs, one output cell (rmax shape; rmin by substitution of the op names) ----
ENTAIL1 = r'''Lemma proof_of_@FN@_entail_wit_1 : @FN@_entail_wit_1.
Proof.
  unfold @FN@_entail_wit_1; left; intros.
  zl_of A. Intros.
  sep_apply (@ARR@.full_split_to_full input_pre retval batch_pre A).
  Exists (sublist 0 retval A ++ T) retval.
  entailer!.
  - apply rv_@M@_base; lia.
  - rewrite Zlength_app, Zlength_sublist by lia. lia.
  - apply (rv_room_init @N@ batch_pre retval); assumption.
  - apply (rv_vsetvl_le @N@ batch_pre retval); [lia|assumption].
  - lia.
Qed.
'''
ENTAIL2 = r'''Lemma proof_of_@FN@_entail_wit_2 : @FN@_entail_wit_2.
Proof.
  unfold @FN@_entail_wit_2; right; intros.
  subst k_2.
  assert (Hle : retval_2 <= @N@) by (apply (rv_vsetvl_le @N@ batch retval_2); [lia|assumption]).
  assert (Hv : retval_2 <= vlmax) by (apply (rv_room_le @N@ batch vlmax retval_2); [assumption|lia|lia]).
  entailer!.
  - replace (batch_pre - (batch - retval_2)) with (batch_pre - batch + retval_2) by lia.
    replace (batch - (batch - retval_2)) with retval_2 by lia.
    apply rv_chunk; try lia; assumption.
  - replace (batch - (batch - retval_2)) with retval_2 by lia.
    rewrite (rv_sub_sub A retval_2 batch (batch_pre - batch) batch_pre) by lia.
    f_equal; lia.
  - apply (rv_room_step @N@ batch vlmax retval_2); [assumption|lia].
  - rewrite rv_@V@_Zlength. assumption.
  - replace (batch_pre - (batch - retval_2)) with ((batch_pre - batch) + retval_2) by lia.
    apply (rv_@M@_step A V_2 _ (batch_pre - batch) retval_2 vlmax @N@); try lia; try assumption.
    intros j Hj.
    rewrite app_Znth1 by (rewrite Zlength_sublist by (try rewrite Zlength_sublist; lia); lia).
    rewrite Znth_sublist0 by lia.
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    f_equal. lia.
Qed.
'''
RETURN1 = r'''Lemma proof_of_@FN@_return_wit_1 : @FN@_return_wit_1.
Proof.
  unfold @FN@_return_wit_1; left; intros.
  assert (Hb : batch = 0) by lia. subst batch.
  rewrite Z.sub_0_r in PreH10. subst k.
  rewrite !Znth0_cons in PreH1.
  assert (Hr : retval_2 = @OP@_values Init batch_pre A).
  { rewrite PreH1. rewrite (rv_@OP@_values_all A Init batch_pre) by assumption.
    rewrite (rv_@M@_fold (sublist 0 batch_pre A) V vlmax Init) by (try lia; assumption).
    rewrite sublist_self by lia. reflexivity. }
  rewrite (rv_sublist_end A batch_pre) by assumption.
  rewrite (sublist_self A batch_pre) by lia.
  replace (output_pre + 0 * sizeof (@CT@)) with output_pre by lia.
  rewrite Hr.
  rewrite @ARR@.full_empty.
  entailer!.
Qed.
'''

SAFETY = r'''Lemma proof_of_@N@ : @N@.
Proof.
  unfold @N@; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite @SZ@; lia).
Qed.
'''
PURE = r'''Lemma proof_of_@N@ : @N@.
Proof.
  unfold @N@; @DISJ@intros; entailer!. all: try kvsl.
Qed.
'''
PSOLVE_PURE = r'''Lemma proof_of_@N@ : @N@.
Proof.
  unfold @N@; intros _; unfold @N@_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite @SZ@; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold @UNDEF@; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
'''
PSOLVE_PLAIN = r'''Lemma proof_of_@N@ : @N@.
Proof.
  unfold @N@; intros; entailer!. all: try kvsl.
  all: try (replace (output_pre + 0 * sizeof (@CT@)) with output_pre by (rewrite @SZ@; lia); apply store_@ST@_undef_store_@ST@).
  all: try apply @ARR@.full_to_undef_full.
  all: try (unfold @UNDEF@; csimpl; entailer!).
Qed.
'''


def subst(text, d):
    for k, v in d.items():
        text = text.replace('@' + k + '@', v)
    return text


def params(k, vlen, ns, fn):
    t = k.t
    d = dict(FN=fn, N=str(vlen), N8=str(vlen // 8), ARR=k.ty['ARR'], CT='CHAR' if t == 's8' else 'UCHAR', ST='char' if t == 's8' else 'uchar',
             SZ='sizeof_char' if t == 's8' else 'sizeof_uchar')
    p = 'Model.UndefStructPred' + ('vint8' if t == 's8' else 'vuint8')
    d['UNDEF'] = p + 'm8_t, ' + p + 'm1_t'
    return d


def goal_blocks(goal):
    """name -> text block of every Definition in the goal file, and the list of VC_Correct axiom names."""
    mt = goal[goal.index('Module Type VC_Correct.'):]
    names = re.findall(r'Axiom proof_of_(\w+) :', mt)
    return names


def definition_text(goal, name):
    m = re.search(r'Definition %s :=\s*\n(.*?)(?=\nDefinition |\nModule Type )' % re.escape(name), goal, re.S)
    return m.group(1) if m else ''


def body(k, vlen, fn, goal):
    if k.two:
        from rvvbody2 import hand_two
        hands = hand_two(k, vlen, fn)
    else:
        op = k.ops[0]
        M, V = ('mx', 'vmax') if op == 'max' else ('mn', 'vmin')
        d = dict(params(k, vlen, None, fn), M=M, V=V, OP='r' + op)
        d['OP'] = 'rmax' if op == 'max' else 'rmin'
        hands = {'entail_wit_1': subst(ENTAIL1, d), 'entail_wit_2': subst(ENTAIL2, d), 'return_wit_1': subst(RETURN1, d)}
    d0 = params(k, vlen, None, fn)
    out = [subst(PRE, d0)]
    names = goal_blocks(goal)
    for n in names:
        short = n[len(fn) + 1:]
        if short in hands:
            out.append(hands[short])
            continue
        d = dict(d0, N=n)
        txt = definition_text(goal, n)
        disj = '\n) \\/\n(' in txt or txt.lstrip().startswith('(\nforall') and '\\/' in txt
        d['DISJ'] = 'right; ' if (disj and n.endswith('_pure')) else ''
        if re.search(r'_safety_wit_\d+$', n):
            out.append(subst(SAFETY, d))
        elif n.endswith('_pure'):
            out.append(subst(PURE, d))
        elif re.search(r'_partial_solve_wit_\d+$', n):
            if n + '_pure' in names:
                out.append(subst(PSOLVE_PURE, d))
            else:
                out.append(subst(PSOLVE_PLAIN, d))
        else:
            raise SystemExit('unhandled obligation ' + n)
    return ''.join(out)


HEADER = r'''Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VekLib Require Import Vspec RvvLanes.
From VekRvv Require Import @SCH@_strategy_goal @SCH@_strategy_proof mod1_strategy_goal mod1_strategy_proof.
From @NS@ Require Import @STEM@_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_@STEM@ : @STEM@_goal.VC_Correct.
Include @CHK@.
Include CheckedMod1.
'''


def header(k, ns, stem):
    sch, chk = ('rvv_char', 'CheckedRvvChar') if k.t == 's8' else ('rvv_uchar', 'CheckedRvvUChar')
    return (HEADER.replace('@SCH@', sch).replace('@CHK@', chk).replace('@NS@', ns).replace('@STEM@', stem))


MODEL = r'''(* Per-VLEN model of the RVV units: undefined-struct predicates of the vector register types
   (a vector register is a struct with one 8-bit array field "s"; m8 has @N@ lanes, m1 has @N8@). *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvint8m8_t (p : Z) : Assertion :=
  CharArray.undef_full &(p # "vint8m8_t" ->ₛ "s") @N@.
Definition UndefStructPredvint8m1_t (p : Z) : Assertion :=
  CharArray.undef_full &(p # "vint8m1_t" ->ₛ "s") @N8@.
Definition UndefStructPredvuint8m8_t (p : Z) : Assertion :=
  UCharArray.undef_full &(p # "vuint8m8_t" ->ₛ "s") @N@.
Definition UndefStructPredvuint8m1_t (p : Z) : Assertion :=
  UCharArray.undef_full &(p # "vuint8m1_t" ->ₛ "s") @N8@.
'''


def model(vlen):
    import os
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'contracts', 'rvv', 'Model.v.in')
    return open(p).read().replace('@N@', str(vlen)).replace('@N8@', str(vlen // 8))
