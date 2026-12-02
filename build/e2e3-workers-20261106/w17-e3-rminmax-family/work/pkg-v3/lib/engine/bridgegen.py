"""Generators of spec.c (only `equivalent`), proof/bridge/bridge.c (callee contracts + comparator),
spec/observation.v and proof/bridge/bridge_checked.v for a kernel key."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kdef import K  # noqa: E402


def preamble(k):
    A = k.ty['ARR']
    lines = ['(%s::full : Z -> Z -> list Z -> Assertion)' % A]
    lines += ['(r%s_values : Z -> Z -> list Z -> Z)' % o for o in k.ops]
    lines += ['(outputs_related : Z -> Z -> Prop)', '(returned_one : Z -> Prop) */']
    typedefs = 'typedef unsigned long long size_t;\n'
    typedefs += 'typedef %s %s;\n' % ('signed char' if k.t == 's8' else 'unsigned char', k.ty['CT'])
    return ('/*@ Import Coq Require Import VekLib.Vspec */\n'
            '/*@ Import Coq Require Import VektoSpec.Observation */\n'
            '/*@ Extern Coq ' + '\n               '.join(lines) + '\n' + typedefs)


def equivalent_text(k):
    A, ST, C = k.ty['ARR'], k.ty['ST'], k.ty['CT']
    lo, hi = k.ty['LO'], k.ty['HI']
    sig = 'int equivalent(size_t n, const %s* input, %s* out_neon, %s* out_rvv)' % (C, C, C)
    if not k.two:
        o = k.ops[0]
        return (sig + '\n'
                '/*@ With (A : list Z) (Init : Z)\n'
                '    Require 0 < n && n <= 9223372036854775807 && input != 0 && out_neon != 0 && out_rvv != 0 &&\n'
                '            %s <= Init && Init <= %s &&\n'
                '            %s::full(input, n, A) * store(out_neon, %s, Init) * store(out_rvv, %s, Init)\n'
                '    Ensure exists (X : Z) (Y : Z), __return == 1 && outputs_related(X, Y) &&\n'
                '           %s::full(input@pre, n@pre, A) * store(out_neon@pre, %s, X) * store(out_rvv@pre, %s, Y) */\n'
                '{\n'
                '  %s(n, input, out_neon, 0);\n'
                '  %s(n, input, out_rvv, 0);\n'
                '  return compare_outputs(out_neon, out_rvv);\n'
                '}\n') % (lo, hi, A, ST, ST, A, ST, ST, k.neon_fn, k.rvv_fn)
    return (sig + '\n'
            '/*@ With (A : list Z) (Imin : Z) (Imax : Z)\n'
            '    Require 0 < n && n <= 9223372036854775807 && input != 0 && out_neon != 0 && out_rvv != 0 &&\n'
            '            %s <= Imin && Imin <= %s && %s <= Imax && Imax <= %s &&\n'
            '            %s::full(input, n, A) * store(out_neon, %s, Imin) * store(out_neon + 1, %s, Imax) *\n'
            '            store(out_rvv, %s, Imin) * store(out_rvv + 1, %s, Imax)\n'
            '    Ensure exists (X0 : Z) (X1 : Z) (Y0 : Z) (Y1 : Z), __return == 1 &&\n'
            '           outputs_related(X0, Y0) && outputs_related(X1, Y1) &&\n'
            '           %s::full(input@pre, n@pre, A) * store(out_neon@pre, %s, X0) * store(out_neon@pre + 1, %s, X1) *\n'
            '           store(out_rvv@pre, %s, Y0) * store(out_rvv@pre + 1, %s, Y1) */\n'
            '{\n'
            '  %s(n, input, out_neon, 0);\n'
            '  %s(n, input, out_rvv, 0);\n'
            '  return compare_outputs2(out_neon, out_rvv);\n'
            '}\n') % (lo, hi, lo, hi, A, ST, ST, ST, ST, A, ST, ST, ST, ST, k.neon_fn, k.rvv_fn)


def spec_c(k):
    head = ('/* %s: A = impl/%s-neon-u32-acc2.c (NEON, unmodified); B = variants/%s-rvv-u8v.tu.c (RVV): the tail-undisturbed (_tu) FIX of\n'
            ' * impl/%s-rvv-u8v.c, NOT the original. The original B is NOT equivalent to A (see ledger.json, gate original_counterexample);\n'
            ' * this file and the proofs below are about A versus the fixed B.\n'
            ' * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.\n'
            ' *   Require: 0 < n <= 2^63-1 (ptrdiff-representable object size); the n input bytes are readable;\n'
            ' *            the two output areas are distinct writable cells holding the same initial value(s)\n'
            ' *            (the reduction accumulates onto the initial output value); every value of the element type\n'
            ' *            is allowed for input and initial outputs.\n'
            ' *   Ensure : the outputs of the two kernels are related by outputs_related (spec/observation.v: equality).\n'
            ' * The callees contracts are in proof/bridge/bridge.c (bodies: A = the unmodified NEON kernel, B = the tail-undisturbed variant\n'
            ' * (not the original B), both proved in the units; see ledger.json).\n */\n') % (k.key, k.key, k.key, k.key)
    return head + preamble(k) + '\n' + equivalent_text(k)


def compare_text(k):
    ST, C = k.ty['ST'], k.ty['CT']
    if not k.two:
        return ('int compare_outputs(const %s* left, const %s* right)\n'
                '/*@ With (X : Z) (Y : Z)\n'
                '    Require outputs_related(X, Y) && store(left, %s, X) * store(right, %s, Y)\n'
                '    Ensure returned_one(__return) && store(left@pre, %s, X) * store(right@pre, %s, Y) */\n'
                '{\n  return *left == *right;\n}\n') % (C, C, ST, ST, ST, ST)
    return ('int compare_outputs2(const %s* left, const %s* right)\n'
            '/*@ With (X0 : Z) (X1 : Z) (Y0 : Z) (Y1 : Z)\n'
            '    Require outputs_related(X0, Y0) && outputs_related(X1, Y1) &&\n'
            '            store(left, %s, X0) * store(left + 1, %s, X1) * store(right, %s, Y0) * store(right + 1, %s, Y1)\n'
            '    Ensure returned_one(__return) &&\n'
            '           store(left@pre, %s, X0) * store(left@pre + 1, %s, X1) * store(right@pre, %s, Y0) * store(right@pre + 1, %s, Y1) */\n'
            '{\n  return *left == *right && left[1] == right[1];\n}\n') % ((C, C) + (ST,) * 8)


def bridge_c(k):
    c = k.contract()
    return ('/* Bridge layer of the %s package (A = NEON u32-acc2, B = RVV u8v).\n'
            ' * Contracts of the two kernels (bodies: the unmodified originals / the tail-undisturbed variant,\n'
            ' * proved in proof/units) and the comparator. The same contract text is used by the kernel units\n'
            ' * (checked by proof/check.py). Meaning: rmin/rmax_values(Init, n, A) = min/max(Init, A[0..n)). */\n'
            % k.key + preamble(k) +
            k.sig(k.neon_fn) + '\n' + c + ';\n\n' + k.sig(k.rvv_fn) + '\n' + c + ';\n\n' + compare_text(k))


OBSERVATION = ('(* Observation relation of the %s equivalence (reviewed together with spec.c).\n'
               '   The kernels write %s; the relation is exact (integer) equality. *)\n'
               'From Coq Require Import ZArith.\n\n'
               'Definition outputs_related (x y : Z) : Prop := x = y.\n')


def observation_v(k):
    return OBSERVATION % (k.key, 'two %s values (min, max)' % k.t if k.two else 'one %s value' % k.t)


def write_all(k, pkg):
    pkg = str(pkg)
    for rel, text in (('spec.c', spec_c(k)), ('proof/bridge/bridge.c', bridge_c(k)), ('spec/observation.v', observation_v(k))):
        os.makedirs(os.path.dirname(os.path.join(pkg, rel)), exist_ok=True)
        with open(os.path.join(pkg, rel), 'w') as f:
            f.write(text)


if __name__ == '__main__':
    write_all(K(sys.argv[1]), sys.argv[2])
