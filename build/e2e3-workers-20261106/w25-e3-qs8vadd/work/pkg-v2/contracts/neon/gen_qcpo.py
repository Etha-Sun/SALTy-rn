#!/usr/bin/env python3
"""Generates the NEON intrinsic contract library qcpo_neon.h (X-C out-parameter form, flat struct vectors) used by
qs8-vadd-minmax neon-ld64-u32.  Functional contracts: every computed lane is a named Coq function of the input lanes
(contracts/neon/NeonScalar.v); data movement is written as lane copies.  usage: gen_qcpo.py > qcpo_neon.h"""

T = {  # struct -> (QCP element type, lanes)
    "int8x8_t": ("char", 8), "int8x16_t": ("char", 16), "int16x4_t": ("short", 4), "int16x8_t": ("short", 8),
    "int32x4_t": ("int", 4), "uint16x4_t": ("unsigned short", 4), "uint32x2_t": ("unsigned int", 2)}

out = []
w = out.append


def st(a, i, ty, v):
    return "store(&(%s->s%d),%s,%s)" % (a, i, ty, v)


def fields(a, xs, ty):
    return " * ".join(st(a, i, ty, xs[i]) for i in range(len(xs)))


def ufields(a, n, ty):
    return " * ".join("undef_data_at(&(%s->s%d),%s)" % (a, i, ty) for i in range(n))


def names(p, n):
    return ["%s%d" % (p, i) for i in range(n)]


def withs(ns):
    return " ".join("(%s:Z)" % n for n in ns)


def D(sig, ns, req, ens):
    w("%s\n/*@ %sRequire %s\n    Ensure %s */;" % (sig, ("With %s\n    " % withs(ns)) if ns else "", req, ens))


def ptr(ty, n):
    return "const %s *%s" % (ty, n)


# ---- vdup
for fn, ty, ct in (("vdup_n_s8", "int8x8_t", "int8_t"), ("vdupq_n_s8", "int8x16_t", "int8_t"), ("vdupq_n_s16", "int16x8_t", "int16_t"),
                   ("vdupq_n_s32", "int32x4_t", "int32_t")):
    e, n = T[ty]
    lo = {"char": "-128", "short": "-32768", "int": "-2147483648"}[e]
    hi = {"char": "127", "short": "32767", "int": "2147483647"}[e]
    D("void qcpo_%s(%s *qcp_r, %s a0)" % (fn, ty, ct), [], "%s <= a0 && a0 <= %s && %s" % (lo, hi, ufields("qcp_r", n, e)),
      fields("qcp_r", ["a0"] * n, e))

# ---- vld1_s8
D("void qcpo_vld1_s8(int8x8_t *qcp_r, const int8_t * a0)", ["b", "n", "i"] , "0 <= i && i + 8 <= n && a0 == b + i && %s * CharArray::full(b, n, T)" % ufields("qcp_r", 8, "char"),
  "CharArray::full(b, n, T) * %s" % fields("qcp_r", ["Znth(i + %d, T, 0)" % j for j in range(8)], "char"))
out[-1] = out[-1].replace("With (b:Z) (n:Z) (i:Z)", "With (b:Z) (n:Z) (i:Z) (T:list Z)")


def unary(fn, tout, tin, rets, lane=None, kind=None):
    eo, no = T[tout]
    ei, ni = T[tin]
    a = names("x", ni)
    ret = rets(a)
    D("void qcpo_%s(%s *qcp_r, %s)" % (fn, tout, ptr(tin, "a0")), a,
      "%s * %s" % (ufields("qcp_r", no, eo), fields("a0", a, ei)),
      "%s * %s" % (fields("a0", a, ei), fields("qcp_r", ret, eo)))


unary("vget_low_s16", "int16x4_t", "int16x8_t", lambda a: a[:4])
unary("vget_high_s16", "int16x4_t", "int16x8_t", lambda a: a[4:])
unary("vget_low_s8", "int8x8_t", "int8x16_t", lambda a: a[:8])
unary("vmovl_s16", "int32x4_t", "int16x4_t", lambda a: a)
unary("vqmovn_s32", "int16x4_t", "int32x4_t", lambda a: ["nl_qmovn32(%s)" % x for x in a])
unary("vqmovn_s16", "int8x8_t", "int16x8_t", lambda a: ["nl_qmovn16(%s)" % x for x in a])
unary("vreinterpret_u32_s8", "uint32x2_t", "int8x8_t", lambda a: ["nl_u32(%s, %s, %s, %s)" % tuple(a[4 * k:4 * k + 4]) for k in range(2)])
unary("vreinterpret_u16_s8", "uint16x4_t", "int8x8_t", lambda a: ["nl_u16(%s, %s)" % tuple(a[2 * k:2 * k + 2]) for k in range(4)])


def binary(fn, tout, ta, tb, lane=None, rets=None):
    eo, no = T[tout]
    ea, na = T[ta]
    eb, nb = T[tb]
    a, b = names("x", na), names("y", nb)
    ret = rets(a, b) if rets else ["%s(%s, %s)" % (lane, a[i], b[i]) for i in range(no)]
    D("void qcpo_%s(%s *qcp_r, %s, %s)" % (fn, tout, ptr(ta, "a0"), ptr(tb, "a1")), a + b,
      "%s * %s * %s" % (ufields("qcp_r", no, eo), fields("a0", a, ea), fields("a1", b, eb)),
      "%s * %s * %s" % (fields("a0", a, ea), fields("a1", b, eb), fields("qcp_r", ret, eo)))


binary("vsubl_s8", "int16x8_t", "int8x8_t", "int8x8_t", "nl_subl")
binary("vmulq_s32", "int32x4_t", "int32x4_t", "int32x4_t", "nl_mul")
binary("vrshlq_s32", "int32x4_t", "int32x4_t", "int32x4_t", "nl_rshl")
binary("vqaddq_s16", "int16x8_t", "int16x8_t", "int16x8_t", "nl_qadd16")
binary("vmax_s8", "int8x8_t", "int8x8_t", "int8x8_t", "nl_smax")
binary("vmin_s8", "int8x8_t", "int8x8_t", "int8x8_t", "nl_smin")
binary("vmaxq_s8", "int8x16_t", "int8x16_t", "int8x16_t", "nl_smax")
binary("vminq_s8", "int8x16_t", "int8x16_t", "int8x16_t", "nl_smin")
binary("vcombine_s16", "int16x8_t", "int16x4_t", "int16x4_t", rets=lambda a, b: a + b)
binary("vcombine_s8", "int8x16_t", "int8x8_t", "int8x8_t", rets=lambda a, b: a + b)

# ---- vmlaq_s32(a, b, c) = a + b*c
a, b, c = names("x", 4), names("y", 4), names("z", 4)
D("void qcpo_vmlaq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1, const int32x4_t *a2)", a + b + c,
  "%s * %s * %s * %s" % (ufields("qcp_r", 4, "int"), fields("a0", a, "int"), fields("a1", b, "int"), fields("a2", c, "int")),
  "%s * %s * %s * %s" % (fields("a0", a, "int"), fields("a1", b, "int"), fields("a2", c, "int"),
                         fields("qcp_r", ["nl_mla(%s, %s, %s)" % (a[i], b[i], c[i]) for i in range(4)], "int")))

# ---- vext_s8(a, b, n)
a, b = names("x", 8), names("y", 8)
D("void qcpo_vext_s8(int8x8_t *qcp_r, const int8x8_t *a0, const int8x8_t *a1, int n)", a + b,
  "0 <= n && n <= 8 && %s * %s * %s" % (ufields("qcp_r", 8, "char"), fields("a0", a, "char"), fields("a1", b, "char")),
  "%s * %s * %s" % (fields("a0", a, "char"), fields("a1", b, "char"),
                    fields("qcp_r", ["nl_ext(n@pre, %d, %s)" % (i, ", ".join(a + b)) for i in range(8)], "char")))

# ---- stores (CharArray, moving base)
CA = "CharArray::undef_full"


def store_fn(fn, ptype, ty, ls, lane, ret_list):
    e, n = T[ty]
    a = names("x", n)
    extra = ", int lane" if lane else ""
    lreq = ("0 <= lane && lane < %d && " % n) if lane else ""
    D("void qcpo_%s(%s a0, const %s *a1%s)" % (fn, ptype, ty, extra), ["m"] + a,
      "%s%d <= m && %s(a0, m) * %s" % (lreq, ls, CA, fields("a1", a, e)),
      "CharArray::full(a0@pre, %d, %s) * %s(a0@pre + %d * sizeof(char), m - %d) * %s" % (ls, ret_list(a), CA, ls, ls, fields("a1", a, e)))


store_fn("vst1_s8", "int8_t *", "int8x8_t", 8, False, lambda a: "nl_l8(%s)" % ", ".join(a))
store_fn("vst1q_s8", "int8_t *", "int8x16_t", 16, False, lambda a: "nl_l16(%s)" % ", ".join(a))
store_fn("vst1_lane_u32", "int8_t *", "uint32x2_t", 4, True, lambda a: "nl_b4(nl_sel2(lane@pre, %s))" % ", ".join(a))
store_fn("vst1_lane_u16", "int8_t *", "uint16x4_t", 2, True, lambda a: "nl_b2(nl_sel4(lane@pre, %s))" % ", ".join(a))
store_fn("vst1_lane_s8", "int8_t *", "int8x8_t", 1, True, lambda a: "nl_l1(nl_sel8(lane@pre, %s))" % ", ".join(a))

# ---- struct copy (X-C qcp_copy_T)
for ty in ("int32x4_t", "int8x16_t", "int8x8_t"):
    e, n = T[ty]
    a = names("x", n)
    D("void qcp_copy_%s(%s *dst, const %s *src)" % (ty, ty, ty), a, "%s * %s" % (ufields("dst", n, e), fields("src", a, e)),
      "%s * %s" % (fields("src", a, e), fields("dst", a, e)))

print("/* GENERATED by contracts/neon/gen_qcpo.py -- do not edit. NEON intrinsic contract library (functional, out-parameter form). */")
print("/*@ Import Coq Require Import NeonScalar */\n/*@ Import Coq Require Import NeonArrays */")
print("/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)\n               (CharArray::undef_full : Z -> Z -> Assertion)\n"
      "               (Znth : {A} -> Z -> list A -> A -> A)\n               (sublist : {A} -> Z -> Z -> list A -> list A)\n"
      "               (app : {A} -> list A -> list A -> list A)\n               (Zlength : {A} -> list A -> Z)\n"
      "               (nl_vadd : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z)\n"
      "               (nl_pref : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Z -> list Z -> Prop)\n"
      + "\n".join("               (UndefStructPred%s : Z -> Assertion)" % t for t in T) + " */")
print('/*@ include strategies "vadd_neon_arrays.strategies" */')
print("/*@ Extern Coq (nl_subl : Z -> Z -> Z)\n               (nl_mul : Z -> Z -> Z)\n               (nl_mla : Z -> Z -> Z -> Z)\n"
      "               (nl_rshl : Z -> Z -> Z)\n               (nl_qmovn32 : Z -> Z)\n               (nl_qmovn16 : Z -> Z)\n"
      "               (nl_qadd16 : Z -> Z -> Z)\n               (nl_smax : Z -> Z -> Z)\n               (nl_smin : Z -> Z -> Z)\n"
      "               (nl_u32 : Z -> Z -> Z -> Z -> Z)\n               (nl_u16 : Z -> Z -> Z)\n"
      "               (nl_b4 : Z -> list Z)\n               (nl_b2 : Z -> list Z)\n               (nl_sel2 : Z -> Z -> Z -> Z)\n"
      "               (nl_sel4 : Z -> Z -> Z -> Z -> Z -> Z)\n               (nl_sel8 : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z)\n"
      "               (nl_l1 : Z -> list Z)\n               (nl_l8 : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)\n"
      "               (nl_l16 : %s -> list Z)\n               (nl_ext : %s -> Z)\n               (nlane : %s -> Z) */" % (" -> ".join(["Z"] * 16), " -> ".join(["Z"] * 18), " -> ".join(["Z"] * 10)))
print("\n".join(out))
