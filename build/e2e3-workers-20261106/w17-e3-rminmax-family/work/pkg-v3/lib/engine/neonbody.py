"""Deterministic generator of kernel.body.v (Coq proofs of every QCP obligation of a NEON kernel unit) and of the header of
kernel_checked.v for the s8/u8 rmin/rmax/rminmax packages.  The obligations are enumerated from the QCP goal file;
generic tactics handle every witness except the hand proofs of the loop machinery (entail_wit_*, reduce return_wit,
partial_solve_wit of the last lane read), which are templates instantiated per (type, operation chain)."""
import re

HEADER = r'''Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VekLib Require Import Vspec NeonModel NeonLanes.
From VekNeon Require Import @SCH@_strategy_goal @SCH@_strategy_proof.
From @NS@ Require Import @STEM@_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_@STEM@ : @STEM@_goal.VC_Correct.
Include @CHK@.
'''

PRE_COMMON = r'''Ltac szn := repeat (first [rewrite sizeof_char in * | rewrite sizeof_uchar in * | rewrite Z.quot_1_r in * | rewrite Z.mul_1_r in *]).
Ltac sbst := repeat match goal with H : ?a = _ |- _ => is_var a; subst a end.
Ltac fin1 := first [ reflexivity | lia
  | (rewrite Znth_vgen by lia; first [reflexivity | lia | (f_equal; try f_equal; lia)]) ].
Ltac char_rng v H :=
  match goal with
  | |- context[store_char ?x v] => prop_apply (store_char_range x v); Intros_p H
  end.
Ltac char_ranges_done :=
  try (change Byte.min_signed with (-128) in *; change Byte.max_signed with 127 in *).
Ltac uchar_rng v H :=
  match goal with
  | |- context[store_uchar ?x v] => prop_apply (store_uchar_range x v); Intros_p H
  end.
Ltac uchar_ranges_done :=
  try (change Byte.max_unsigned with 255 in *).

Lemma s8_id : forall x, -128 <= x <= 127 -> signed_last_nbits x 8 = x.
Proof.
  intros x H. apply signed_last_nbits_eq; [lia|].
  replace (2 ^ (8 - 1)) with 128 by reflexivity. lia.
Qed.

Lemma u8_id : forall x, 0 <= x <= 255 -> unsigned_last_nbits x 8 = x.
Proof.
  intros x H. apply unsigned_last_nbits_eq.
  replace (2 ^ 8) with 256 by reflexivity. lia.
Qed.

Lemma merge_cell_@T@ : forall x n m a l, 0 <= n < m ->
  (x + n) # @CH@ |-> a ** @ARR@.missing_i x n 0 m l |-- @ARR@.full x m (replace_Znth n a l).
Proof.
  intros. pose proof (@ARR@.missing_i_merge_to_full x n m a l H) as M. cbv beta in M.
  rewrite sizeof_@SZ@, Z.mul_1_r in M. exact M.
Qed.

Lemma lane_of_pack_@T@ : forall w m0 m1 m2 m3 m4 m5 m6 m7, w = pack8 m0 m1 m2 m3 m4 m5 m6 m7 ->
  (@LO@ <= m0 <= @HI@ /\ @LO@ <= m1 <= @HI@ /\ @LO@ <= m2 <= @HI@ /\ @LO@ <= m3 <= @HI@ /\
   @LO@ <= m4 <= @HI@ /\ @LO@ <= m5 <= @HI@ /\ @LO@ <= m6 <= @HI@ /\ @LO@ <= m7 <= @HI@) ->
  @LANE@ w 0 = m0 /\ @LANE@ w 1 = m1 /\ @LANE@ w 2 = m2 /\ @LANE@ w 3 = m3 /\
  @LANE@ w 4 = m4 /\ @LANE@ w 5 = m5 /\ @LANE@ w 6 = m6 /\ @LANE@ w 7 = m7.
Proof.
  intros w m0 m1 m2 m3 m4 m5 m6 m7 -> (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  apply @LANE@_pack8; assumption.
Qed.

Ltac rngs := repeat split; try unfold zmax; try unfold zmin;
  repeat match goal with |- context[@LANE@ ?w ?k] =>
    let H := fresh "R" in pose proof (@LANE@_range w k) as H; generalize dependent (@LANE@ w k) end;
  intros; lia.
'''

PRE_OP = r'''Lemma lane_inv_ranges_@OP@ : forall init A pos m off V n, lane_inv_@OP@ init A pos m off V ->
  @LO@ <= init <= @HI@ -> @LST@ A n -> pos <= n -> forall j, 0 <= j < 16 -> @LO@ <= Znth j V 0 <= @HI@.
Proof.
  intros init A pos m off V n H Hi HA Hp j Hj. eapply lane_inv_range_@T@_@OP@; [exact H | exact Hi | | exact Hj].
  intros i Hi'. apply HA. lia.
Qed.

Ltac vrng_@OP@ V :=
  match goal with
  | H : lane_inv_@OP@ ?i ?A ?p ?m ?o V, HA : @LST@ ?A ?n |- _ =>
    let HR := fresh "HVr" in
    pose proof (lane_inv_ranges_@OP@ i A p m o V n H ltac:(lia) HA ltac:(lia)) as HR;
    pose proof (HR 0 ltac:(lia)); pose proof (HR 1 ltac:(lia)); pose proof (HR 2 ltac:(lia)); pose proof (HR 3 ltac:(lia));
    pose proof (HR 4 ltac:(lia)); pose proof (HR 5 ltac:(lia)); pose proof (HR 6 ltac:(lia)); pose proof (HR 7 ltac:(lia));
    pose proof (HR 8 ltac:(lia)); pose proof (HR 9 ltac:(lia)); pose proof (HR 10 ltac:(lia)); pose proof (HR 11 ltac:(lia));
    pose proof (HR 12 ltac:(lia)); pose proof (HR 13 ltac:(lia)); pose proof (HR 14 ltac:(lia)); pose proof (HR 15 ltac:(lia));
    clear HR
  end.
'''

# ---- hand proofs (single accumulator chain; @V0@ @V1@ are the lane lists of the chain) ----
H_WIT1 = r'''Lemma proof_of_@FN@_entail_wit_1 : @FN@_entail_wit_1.
Proof.
  unfold @FN@_entail_wit_1. left. intros.
  prop_apply (full_all_range_@T@ input_pre batch_pre A). Intros_p HI.
  szn. entailer!. first [apply Z.mod_1_r | apply Z.rem_1_r | lia].
Qed.
'''
H_WIT2 = r'''Lemma proof_of_@FN@_entail_wit_2 : @FN@_entail_wit_2.
Proof.
  unfold @FN@_entail_wit_2. right. intros.
  szn. try replace (output_pre + 0) with output_pre by lia. entailer!.
Qed.
'''
H_WIT3 = r'''Lemma proof_of_@FN@_entail_wit_3 : @FN@_entail_wit_3.
Proof.
  unfold @FN@_entail_wit_3. right. intros.
  szn. try replace (output_pre + 0) with output_pre by lia.
  Exists (vgen (fun _ => Init) 16) (vgen (fun _ => Init) 16).
  entailer!.
  all: try fin1.
  all: (replace (batch_pre - batch_pre) with 0 by lia; apply lane_init_off_@OP@; lia).
Qed.
'''
H_WIT4 = r'''Lemma proof_of_@FN@_entail_wit_4 : @FN@_entail_wit_4.
Proof.
  unfold @FN@_entail_wit_4. right. intros.
  sbst. szn.
  Exists (vgen (fun j => @Z@ (Znth j @V1@_2 0) (Znth (batch_pre - batch + 16 + j) A 0)) 16)
         (vgen (fun j => @Z@ (Znth j @V0@_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16).
  entailer!.
  all: try fin1.
  all: replace (batch_pre - (batch - 32)) with ((batch_pre - batch) + 32) by lia.
  all: first [ (apply (lane_step_@OP@ 32 Init A (batch_pre - batch) 0 @V0@_2); [lia|lia|lia|assumption])
             | (apply (lane_step_@OP@ 32 Init A (batch_pre - batch) 16 @V1@_2); [lia|lia|lia|assumption]) ].
Qed.
'''
H_WIT5 = r'''Lemma proof_of_@FN@_entail_wit_5 : @FN@_entail_wit_5.
Proof.
  unfold @FN@_entail_wit_5. right. intros.
  sbst. szn.
  Exists @V1@_2 (vgen (fun j => @Z@ (Znth j @V0@_2 0) (Znth j @V1@_2 0)) 16).
  entailer!.
  all: try fin1.
  apply lane_merge_@OP@; assumption.
Qed.
'''
H_WIT6 = r'''Lemma proof_of_@FN@_entail_wit_6 : @FN@_entail_wit_6.
Proof.
  unfold @FN@_entail_wit_6. right. intros.
  sbst. szn.
  Exists @V1@_2 (vgen (fun j => @Z@ (Znth j @V0@_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16).
  entailer!.
  all: try fin1.
  replace (batch_pre - (batch - 16)) with ((batch_pre - batch) + 16) by lia.
  apply (lane_step_@OP@ 16 Init A (batch_pre - batch) 0 @V0@_2); [lia|lia|lia|assumption].
Qed.
'''
H_WIT7 = r'''Lemma proof_of_@FN@_entail_wit_7 : @FN@_entail_wit_7.
Proof.
  unfold @FN@_entail_wit_7. left. intros.
  sbst. szn.
  prop_apply (@ARR@.full_Zlength input_pre batch_pre A). Intros_p HZ.
  pose proof (lane_tree_@OP@ Init A (batch_pre - batch) @V0@_2 ltac:(assumption) ltac:(lia)) as HT.
  unfold tree16_@OP@ in HT.
  pose proof (r@OP@_values_range_@T@ Init (batch_pre - batch) A ltac:(lia) ltac:(lia)
    ltac:(match goal with H : @LST@ A batch_pre |- _ => intros i Hi; apply H; lia end)) as HR.
  Exists @V1@_2 @V0@_2.
  entailer!.
  all: try fin1.
Qed.
'''
H_WIT89 = r'''Lemma proof_of_@FN@_entail_wit_@N@ : @FN@_entail_wit_@N@.
Proof.
  unfold @FN@_entail_wit_@N@. right. intros.
  sbst. szn.
  Exists @V1@_2 @V0@_2.
  sep_apply (@ARR@.full_split_to_missing_i input_pre (batch_pre - batch) batch_pre A 0); [|lia].
  szn.
  entailer!.
  all: try fin1.
Qed.
'''
H_WIT10 = r'''Lemma proof_of_@FN@_entail_wit_10_@N@ : @FN@_entail_wit_10_@N@.
Proof.
  unfold @FN@_entail_wit_10_@N@. right. intros.
  sbst. szn.
  Exists @V1@_2 @V0@_2.
  prop_apply (@ARR@.missing_i_Zlength input_pre (batch_pre - batch) 0 batch_pre A); Intros_p HZ.
  sep_apply (merge_cell_@T@ input_pre (batch_pre - batch) batch_pre (Znth (batch_pre - batch) A 0) A); [|lia].
  rewrite replace_Znth_Znth.
  assert (HR : @LO@ <= Znth (batch_pre - batch) A 0 <= @HI@) by (match goal with H : @LST@ A batch_pre |- _ => apply H; lia end).
  try rewrite (@ID@ _ HR) in *.
  replace (batch_pre - (batch - 1)) with ((batch_pre - batch) + 1) by lia.
  try rewrite r@OP@_values_step in * by lia.
  unfold @Z@ in *.
  entailer!.
  all: try fin1.
Qed.
'''
H_RED = r'''Lemma proof_of_@RED@_return_wit_1 : @RED@_return_wit_1.
Proof.
  unfold @RED@_return_wit_1. right. intros.
  destruct (lane_of_pack_@T@ _ _ _ _ _ _ _ _ _ PreH7 ltac:(rngs)) as (p20 & p21 & p22 & p23 & p24 & p25 & p26 & p27).
  destruct (lane_of_pack_@T@ _ _ _ _ _ _ _ _ _ PreH6 ltac:(rngs)) as (p30 & p31 & p32 & p33 & p34 & p35 & p36 & p37).
  destruct (lane_of_pack_@T@ _ _ _ _ _ _ _ _ _ PreH5 ltac:(rngs)) as (p40 & p41 & p42 & p43 & p44 & p45 & p46 & p47).
  destruct (lane_of_pack_@T@ _ _ _ _ _ _ _ _ _ PreH4 ltac:(rngs)) as (p50 & p51 & p52 & p53 & p54 & p55 & p56 & p57).
  destruct (lane_of_pack_@T@ _ _ _ _ _ _ _ _ _ PreH3 ltac:(rngs)) as (p60 & p61 & p62 & p63 & p64 & p65 & p66 & p67).
  destruct (lane_of_pack_@T@ _ _ _ _ _ _ _ _ _ PreH2 ltac:(rngs)) as (p70 & p71 & p72 & p73 & p74 & p75 & p76 & p77).
  rewrite PreH1, p70, p60, p61, p50, p51, p52, p53, p40, p41, p42, p43, p44, p45, p46, p47,
    p20, p21, p22, p23, p24, p25, p26, p27, p30, p31, p32, p33, p34, p35, p36, p37.
  entailer!.
Qed.
'''
H_PS_PURE = r'''Lemma proof_of_@FN@_partial_solve_wit_@N@_pure : @FN@_partial_solve_wit_@N@_pure.
Proof.
  unfold @FN@_partial_solve_wit_@N@_pure. left. intros.
  sbst. szn. vrng_@OP@ @V0@.
  entailer!. all: try lia.
Qed.

Lemma proof_of_@FN@_partial_solve_wit_@N@ : @FN@_partial_solve_wit_@N@.
Proof.
  unfold @FN@_partial_solve_wit_@N@, @FN@_partial_solve_wit_@N@_aux.
  intros _. intros. sbst. szn. vrng_@OP@ @V0@.
  try (unfold UndefStructPred@US@; csimpl).
  entailer!. all: try lia.
Qed.
'''


def fmt(s, d):
    for k in sorted(d, key=len, reverse=True):
        s = s.replace('@%s@' % k, d[k])
    return s


def goal_names(goal):
    mt = goal[goal.index('Module Type VC_Correct.'):]
    return re.findall(r'Axiom proof_of_(\w+) :', mt)


class Ctx:
    def __init__(self, k, ns, goal):
        self.k, self.ns, self.goal = k, ns, goal
        t = k.t
        lo = k.ty['LO']
        self.d = dict(
            T=t, ARR=k.ty['ARR'], LO='(' + lo + ')' if lo.startswith('-') else lo, HI=k.ty['HI'],
            LST=t + '_list', LANE='lane8s' if t == 's8' else 'lane8u', CH='Char' if t == 's8' else 'UChar',
            SZ='char' if t == 's8' else 'uchar', FN=k.neon_fn, US='int8x16_t' if t == 's8' else 'uint8x16_t',
            ID='s8_id' if t == 's8' else 'u8_id',
            SCH='neon_char' if t == 's8' else 'neon_uchar', CHK='CheckedNeonChar' if t == 's8' else 'CheckedNeonUChar',
            NS=ns)
        self.names = goal_names(goal) if 'Module Type VC_Correct.' in goal else []

    def block(self, name):
        m = re.search(r'Definition %s :=\s*\n(.*?)(?=\nDefinition |\nModule Type )' % re.escape(name), self.goal, re.S)
        return m.group(1) if m else ''


def header(k, ns, stem):
    c = Ctx(k, ns, '')
    return fmt(HEADER, dict(c.d, STEM=stem))


def generic(c, n):
    k = c.k
    blk = c.block(n) + c.block(n + '_aux')
    sb = '' if ('zmax ((lane8' in blk or 'zmin ((lane8' in blk) else 'sbst; '
    left = 'left; ' if c.block(n).startswith('(\nforall') else ''
    if c.d['SZ'] == 'char':
        rx, rt, rd = r'\(\(-128\) <= (\w+)\)', 'char_rng', 'char_ranges_done'
    else:
        rx, rt, rd = r'\(0 <= (\w+)\)', 'uchar_rng', 'uchar_ranges_done'

    def ranges(name):
        seen = []
        for v in re.findall(rx, c.block(name)):
            if v not in seen:
                seen.append(v)
        return ''.join(f'try ({rt} {v} Hr{i}); ' for i, v in enumerate(seen)) + (rd + '; ' if seen else '')
    uz = 'try (unfold zmax in *); try (unfold zmin in *); '
    if n.endswith('_pure'):
        pr = f'unfold {n}; {left}intros; {sb}szn; {ranges(n)}entailer!; {uz}try lia.'
    elif re.search(r'_safety_wit_\d+$', n):
        cs = [x for x in ('INT_MAX', 'INT_MIN') if x in c.block(n)]
        un = f'unfold {", ".join(cs)}; ' if cs else ''
        pr = f'unfold {n}; intros; entailer!; {un}simpl; try lia.'
    elif re.search(r'_partial_solve_wit_\d+$', n):
        aux = n + '_aux'
        rhs = (c.block(aux) or c.block(n)).split('|--', 1)[-1]
        un = '' if 'UndefStructPred' in rhs else 'try (unfold UndefStructPred%s; csimpl); ' % c.d['US']
        if n + '_pure' in c.names:
            pr = f'unfold {n}, {aux}; intros _; intros; {sb}szn; {ranges(aux)}{un}entailer!; {uz}try lia.'
        else:
            pr = f'unfold {n}; intros; {sb}szn; {un}entailer!; {uz}try lia.'
    else:
        rt_ = 'right; ' if n.startswith(k.neon_fn) and 'return_wit' in n else left
        pr = f'unfold {n}; {rt_}intros; sbst; szn; try rewrite Z.sub_0_r in *; entailer!; {uz}try lia.'
    return f'Lemma proof_of_{n} : {n}.\nProof. {pr} Qed.\n'


def chain_d(c, op, V0, V1):
    return dict(c.d, OP=op, Z='z' + op, V0=V0, V1=V1, RED='xnn_reduce_%s_%s' % (op, c.k.t))


def hand_templates(c):
    k = c.k
    out = {}
    fn = c.d['FN']
    if k.two:
        import neonbody2 as n2
        d = chain_d(c, 'min', 'V0', 'V1')
        out[fn + '_entail_wit_1'] = fmt(H_WIT1, d)
        for i, t in ((2, n2.T_WIT2), (3, n2.T_WIT3), (4, n2.T_WIT4), (5, n2.T_WIT5), (6, n2.T_WIT6), (7, n2.T_WIT7)):
            out[fn + '_entail_wit_%d' % i] = fmt(t, d)
        for n in (8, 9):
            out[fn + '_entail_wit_%d' % n] = fmt(n2.T_WIT89, dict(d, N=str(n)))
        for n in (1, 2, 3, 4):
            out[fn + '_entail_wit_10_%d' % n] = fmt(n2.T_WIT10, dict(d, N=str(n)))
        for op, V, nn in (('min', 'V0', '34'), ('max', 'W0', '35')):
            dd = chain_d(c, op, V, V)
            out[dd['RED'] + '_return_wit_1'] = fmt(H_RED, dd)
            t = fmt(H_PS_PURE, dict(dd, N=nn))
            out[fn + '_partial_solve_wit_%s_pure' % nn] = t.split('\n\nLemma ')[0] + '\n'
            out[fn + '_partial_solve_wit_' + nn] = 'Lemma ' + t.split('\n\nLemma ')[1]
        return out
    op = k.ops[0]
    d = chain_d(c, op, 'V0', 'V1')
    out[fn + '_entail_wit_1'] = fmt(H_WIT1, d)
    out[fn + '_entail_wit_2'] = fmt(H_WIT2, d)
    for i, t in enumerate([H_WIT3, H_WIT4, H_WIT5, H_WIT6, H_WIT7]):
        out[fn + '_entail_wit_%d' % (i + 3)] = fmt(t, d)
    for n in (8, 9):
        out[fn + '_entail_wit_%d' % n] = fmt(H_WIT89, dict(d, N=str(n)))
    for n in (1, 2):
        out[fn + '_entail_wit_10_%d' % n] = fmt(H_WIT10, dict(d, N=str(n)))
    out[d['RED'] + '_return_wit_1'] = fmt(H_RED, d)
    pure = [int(m.group(1)) for n in c.names for m in [re.search(r'^%s_partial_solve_wit_(\d+)_pure$' % fn, n)] if m]
    nn = str(max(pure))
    t = fmt(H_PS_PURE, dict(d, N=nn))
    out[fn + '_partial_solve_wit_%s_pure' % nn] = t.split('\n\nLemma ')[0] + '\n'
    out[fn + '_partial_solve_wit_' + nn] = 'Lemma ' + t.split('\n\nLemma ')[1]
    return out


def ps_hand(c):
    """partial_solve_wit of the last lane read (the reduce result feeds a vrng of the lane list): found by name."""
    return {}


def body(k, ns, goal):
    c = Ctx(k, ns, goal)
    hand = hand_templates(c)
    out = [fmt(PRE_COMMON, c.d)]
    for op in k.ops:
        out.append(fmt(PRE_OP, dict(c.d, OP=op)))
    for n in c.names:
        out.append(hand[n] if n in hand else generic(c, n))
    return ''.join(out)


def assemble(k, ns, goal):
    """Parts-based assembly: {file name: text}: kernel_pre.v (shared tactics/lemmas), one part per obligation,
    kernel_checked.v (Checked_kernel : VC_Correct whose fields are the parts)."""
    c = Ctx(k, ns, goal)
    hand = hand_templates(c)
    head = fmt(HEADER, dict(c.d, STEM='kernel'))
    head, _, _ = head.partition('Module Checked_kernel')
    pre = [head, fmt(PRE_COMMON, c.d)] + [fmt(PRE_OP, dict(c.d, OP=op)) for op in k.ops]
    files = {'kernel_pre.v': ''.join(pre)}
    use = 'From %s Require Import kernel_pre.\n' % ns
    final = [head, '', 'Module Checked_kernel : kernel_goal.VC_Correct.\nInclude %s.\n' % c.d['CHK']]
    reqs = []
    for i, n in enumerate(c.names):
        text = hand[n] if n in hand else generic(c, n)
        stem = 'part_%03d' % i
        files[stem + '.v'] = head + use + text
        reqs.append('From %s Require %s.\n' % (ns, stem))
        final.append('Definition proof_of_%s : %s := %s.proof_of_%s.\n' % (n, n, stem, n))
    final[1] = ''.join(reqs)
    final.append('End Checked_kernel.\n')
    files['kernel_checked.v'] = ''.join(final)
    return files
