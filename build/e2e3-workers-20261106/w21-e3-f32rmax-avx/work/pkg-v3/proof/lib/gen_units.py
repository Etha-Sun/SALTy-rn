"""Deterministic generators of the Coq proof-script boilerplate (no proof content is invented here: the hand proofs live in
proof/coq/*/kernel.hand.v; this module only instantiates templates and lists the obligations)."""
import re

def neon_checked(goal_text, header_text, helpers_text, hand_text, ns='RmaxNeon', undefs=('UndefStructPredfloat32x4_t', 'UndefStructPredfloat32x2_t'), extra=''):
    mod = re.search(r'Module Type VC_Correct\.(.*?)End VC_Correct\.', goal_text, re.S).group(1)
    axioms = re.findall(r'^Axiom proof_of_(\S+) :', mod, re.M)
    defs = set(m.group(1) for m in re.finditer(r'^Definition (\S+) :=', goal_text, re.M))
    handed = set(re.findall(r'^Lemma proof_of_(\S+) :', hand_text, re.M))
    o = [helpers_text]
    ud0 = "; ".join("try unfold " + u for u in undefs)
    ud = ud0 + "; try csimpl"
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
    header = header_text.replace('@NS@', ns).replace('@STEM@', 'kernel')
    return header + ''.join(o) + '\n' + hand_text + '\nEnd Checked_kernel.\n'


def x86_checked(goal_text, header_text, helpers_text, hand_text):
    return neon_checked(goal_text, header_text, helpers_text, hand_text, ns='RmaxAvx',
                        undefs=('UndefStructPred__m256', 'UndefStructPred__m128'), extra='; try klia')
