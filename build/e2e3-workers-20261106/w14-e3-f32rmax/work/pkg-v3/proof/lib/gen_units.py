"""Deterministic generators of the annotated C units and of the Coq proof-script boilerplate (no proof content is invented here:
the hand proofs live in proof/coq/*/kernel.hand.v; this module only instantiates templates and lists the obligations)."""
from pathlib import Path
import re

RVV_FILES = [('contracts/rvv/frontend.h.in', 'frontend.h'), ('contracts/rvv/decls.h.in', 'decls.h'),
             ('proof/units/rvv/inv.h.in', 'inv.h'), ('proof/units/rvv/kernel.c.in', 'kernel.c'),
             ('contracts/rvv/Model.v.in', 'Model.v')]
NEON_COPY = ['frontend.h', 'decls.h', 'Model.v']
UINT = 'unsigned int'


def rvv_subst(text, vlen):
    return text.replace('@N@', str(vlen // 4)).replace('@N1@', str(vlen // 32)).replace('@V@', str(vlen))


def rvv_unit(vlen, out, pkg):
    assert vlen in (128, 256, 512)
    out.mkdir(parents=True, exist_ok=True)
    for src, dst in RVV_FILES:
        (out / dst).write_text(rvv_subst((pkg / src).read_text(), vlen))


def neon_unit(out, pkg):
    out.mkdir(parents=True, exist_ok=True)

    def st(m):
        var, lst = m.group(1), m.group(2)
        return ' * '.join('store(&(%s.s%d),%s,Znth(%d,%s,0))' % (var, k, UINT, k, lst) for k in range(4))

    def stb(m):
        var, vals = m.group(1), m.group(2).split(',')
        return ' * '.join('store(&(%s.s%d),%s,%s)' % (var, k, UINT, vals[k]) for k in range(4))

    text = (pkg / 'proof/units/neon/kernel.c.in').read_text()
    text = re.sub(r'\{ST:(\w+):(\w+)\}', st, text)
    text = re.sub(r'\{STB:(\w+):([^}]+)\}', stb, text)
    (out / 'kernel.c').write_text(text)
    for name in NEON_COPY:
        (out / name).write_text((pkg / 'contracts/neon' / name).read_text())


def rvv_checked(vlen, ns, goal_text, header_text, hand_text):
    """kernel_checked.v of the RVV unit: header + generated proofs of the routine witnesses + the hand proofs."""
    stem = re.search(r'Definition (\S+)_safety_wit_1 :=', goal_text).group(1)
    names = [m.group(1) for m in re.finditer(r'^Definition (\S+) :=', goal_text, re.M)]
    names = [n for n in names if 'split_goal' not in n]
    short = [n[len(stem) + 1:] for n in names]
    o = ["Ltac kvsl := match goal with H : vsetvl_rel _ _ _ |- _ => unfold vsetvl_rel in H; destruct H as [H|[H|H]]; lia end.\n",
         "Lemma kdr : forall b, 0 <= b -> Z.rem b 4 = 0 -> b = 4 * (b / 4).\nProof. intros b Hb H. rewrite Z.rem_mod_nonneg in H by lia. pose proof (Z.div_mod b 4 ltac:(lia)). lia. Qed.\n",
         "Lemma kdm : forall b, b mod 4 = 0 -> b = 4 * (b / 4).\nProof. intros b H. pose proof (Z.div_mod b 4 ltac:(lia)). lia. Qed.\n",
         "Ltac ksh := repeat rewrite Z.shiftr_div_pow2 in * by lia; try (change (2 ^ 2) with 4 in *); repeat (match goal with H : ?b mod 4 = 0 |- _ => let H' := fresh \"Hdm\" in pose proof (kdm b H) as H'; clear H | H : Z.rem ?b 4 = 0 |- _ => let H' := fresh \"Hdm\" in pose proof (kdr b ltac:(lia) H) as H'; clear H end).\n",
         "Ltac ksub := repeat match goal with H : ?v = Z.shiftr _ 2 |- _ => is_var v; subst v end.\n",
         "Ltac kfin := try apply Z.rem_1_r; try kvsl; try (repeat rewrite sizeof_float in *; lia).\n"]
    for sh in short:
        n = stem + '_' + sh
        if sh.startswith('safety_wit'):
            body = "unfold %s; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_float; lia)." % n
        elif sh.startswith('entail_wit') or sh.startswith('return_wit'):
            continue
        elif sh.endswith('_pure'):
            pre = 'right; ' if sh == 'partial_solve_wit_5_pure' else ''
            body = "unfold %s; %sintros; entailer!. all: try kvsl. all: try (ksh; lia)." % (n, pre)
        elif sh.endswith('_aux'):
            continue
        elif re.fullmatch(r'partial_solve_wit_\d+', sh) and (n + '_pure') in names:
            body = ("unfold %s; intros _; unfold %s_aux; intros; entailer!.\n"
                    "  all: try (repeat rewrite sizeof_float in *; ksh; lia).\n"
                    "  all: try kvsl.\n"
                    "  all: try (unfold Model.UndefStructPredvfloat32m8_t, Model.UndefStructPredvfloat32m1_t; csimpl; entailer!).\n"
                    "  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).\n"
                    "  all: try (ksub; entailer!)." % (n, n))
        elif re.fullmatch(r'partial_solve_wit_\d+', sh):
            body = "unfold %s; intros; entailer!. all: try kvsl. all: try (ksh; lia). all: try (ksub; entailer!). all: try apply UIntArray.full_to_undef_full." % n
        else:
            raise AssertionError('unhandled witness kind ' + sh)
        o.append("Lemma proof_of_%s : %s.\nProof.\n  %s\nQed.\n" % (n, n, body))
    header = header_text.replace('@NS@', ns).replace('@STEM@', 'kernel')
    body = ''.join(o) + '\n' + hand_text
    body = body.replace('@N@', str(vlen // 4)).replace('@N1@', str(vlen // 32))
    return header + body + '\nEnd Checked_kernel.\n'


def neon_checked(goal_text, header_text, helpers_text, hand_text):
    mod = re.search(r'Module Type VC_Correct\.(.*?)End VC_Correct\.', goal_text, re.S).group(1)
    axioms = re.findall(r'^Axiom proof_of_(\S+) :', mod, re.M)
    defs = set(m.group(1) for m in re.finditer(r'^Definition (\S+) :=', goal_text, re.M))
    handed = set(re.findall(r'^Lemma proof_of_(\S+) :', hand_text, re.M))
    o = [helpers_text]
    ud = "try unfold UndefStructPredfloat32x4_t; try unfold UndefStructPredfloat32x2_t; try csimpl"
    ud0 = "try unfold UndefStructPredfloat32x4_t; try unfold UndefStructPredfloat32x2_t"
    fix = "try (rewrite Z.mul_0_l in *); try (rewrite Z.add_0_r in *); try (entailer!)"

    def mk_t(u, f):
        return ("try (rewrite Z.mul_0_l, Z.add_0_r in *); %s; try kland; kred; entailer!; try kundef; try entailer!; %stry (repeat rewrite sizeof_float in *; ksh; kdiv; lia); try (ksub; entailer!)" % (u, f))

    ts = [mk_t(ud0, fix + "; "), mk_t(ud, "")]

    def alts(f):
        return "first [ " + " | ".join("solve [ %s ]" % f(t) for t in ts) + " ]"

    for n in axioms:
        if n in handed:
            continue
        assert 'entail_wit' not in n and 'return_wit' not in n, 'needs hand proof: ' + n
        if 'safety_wit' in n:
            body = "unfold %s; intros; try kland; kred; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_float; lia)" % n
        elif n.endswith('_pure'):
            body = "unfold %s; first [ " % n + " | ".join(
                "solve [ right; intros; %s ] | solve [ left; intros; %s ] | solve [ intros; %s ]" % (t, t, t) for t in ts) + " ]"
        elif re.search(r'partial_solve_wit_\d+$', n) and (n + '_pure') in defs:
            body = alts(lambda t: "unfold %s; intros _; unfold %s_aux; intros; %s" % (n, n, t))
        else:
            body = alts(lambda t: "unfold %s; intros; %s" % (n, t))
        o.append("Lemma proof_of_%s : %s.\nProof.\n  %s.\nQed.\n" % (n, n, body))
    header = header_text.replace('@NS@', 'RmaxNeon').replace('@STEM@', 'kernel')
    return header + ''.join(o) + '\n' + hand_text + '\nEnd Checked_kernel.\n'
