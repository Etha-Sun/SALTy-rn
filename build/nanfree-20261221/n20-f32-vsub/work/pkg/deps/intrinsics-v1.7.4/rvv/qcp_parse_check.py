#!/usr/bin/env python3
"""QCP front-end acceptance of the generated contract headers: for every VLEN, header + a trivial function (Require emp Ensure emp) +
a caller of vsetvl/vle32/vfadd (the QCP run must get through the caller's symbolic execution up to the store, whose Require needs the
caller's array-splitting strategy: that single, expected failure message is checked verbatim).
usage: qcp_parse_check.py <libdir> <run-dir> -> JSON, exit 0 iff all three VLENs behave as expected"""
import json, os, subprocess, sys

ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
lib, run = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
res, errors = {}, []
for vlen in (128, 256, 512):
    d = os.path.join(run, 'qcp%d' % vlen)
    os.makedirs(d, exist_ok=True)
    hdr = open(os.path.join(lib, 'rvv_contracts_vlen%d.h' % vlen)).read()
    N = vlen // 16
    triv = hdr + '\nvoid triv(void)\n/*@ Require emp\n    Ensure emp */\n{\n}\n'
    open(os.path.join(d, 'triv.c'), 'w').write(triv)
    r = subprocess.run([ENV, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + os.path.join(d, 'triv.c'),
                        '--coq-output-dir=' + os.path.join(d, 'out1'), '--coq-logic-path=Triv%d' % vlen], capture_output=True, text=True, timeout=900)
    ok1 = r.returncode == 0
    caller = hdr + r'''
void kern(const float *in, float *out, size_t n)
/*@ With (X : list fp32) (vf : Z -> Z)
    Require 0 < n && n <= 1000 && vsl_ok(%d, vf) && FloatArray::full(in, n, X) * FloatArray::undef_full(out, n)
    Ensure exists Y, FloatArray::full(in@pre, n@pre, X) * FloatArray::full(out@pre, n@pre, Y) */
{
  vfloat32m2_t va, vb;
  size_t vl = __riscv_vsetvl_e32m2(n) /*@ where vf = vf */;
  qcp_p_vle32_v_f32m2(&va, in, vl);
  qcp_p_vfadd_vf_f32m2(&vb, &va, 1.0f, vl);
  qcp_p_vse32_v_f32m2(out, &vb, vl);
}
''' % N
    open(os.path.join(d, 'kern.c'), 'w').write(caller)
    r2 = subprocess.run([ENV, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + os.path.join(d, 'kern.c'),
                         '--coq-output-dir=' + os.path.join(d, 'out2'), '--coq-logic-path=Kern%d' % vlen], capture_output=True, text=True, timeout=900)
    msg = r2.stdout + r2.stderr
    expected = 'Cannot derive the precondition of function qcp_p_vse32_v_f32m2'
    ok2 = expected in msg and 'qcp_p_vle32_v_f32m2' not in msg.split(expected)[0].split('fatal error')[-1:][0]
    # v1.1: vsetvlmax(), vsetvl_e32m1 (vf form), the segment load vlseg6e32 and vget (tuple) go through symbolic execution completely
    N1 = vlen // 32
    caller2 = hdr + r'''
void kern2(const float *in)
/*@ With (X : list fp32) (vf : Z -> Z)
    Require vsl_ok(%d, vf) && FloatArray::full(in, %d, X)
    Ensure FloatArray::full(in@pre, %d, X) */
{
  vfloat32m1x6_t t;
  vfloat32m1_t c;
  size_t vlmax = __riscv_vsetvlmax_e32m4();
  size_t vl = __riscv_vsetvl_e32m1(%d) /*@ where vf = vf */;
  qcp_p_vlseg6e32_v_f32m1x6(&t, in, vl);
  qcp_p_vget_v_f32m1x6_f32m1(&c, &t, 2);
}
''' % (N1, 6 * N1, 6 * N1, N1)
    open(os.path.join(d, 'kern2.c'), 'w').write(caller2)
    r3 = subprocess.run([ENV, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + os.path.join(d, 'kern2.c'),
                         '--coq-output-dir=' + os.path.join(d, 'out3'), '--coq-logic-path=Kern2%d' % vlen], capture_output=True, text=True, timeout=900)
    ok3 = 'Successfully finished symbolic execution' in (r3.stdout + r3.stderr)
    if not ok3:
        errors.append('vlen %d: segment-load caller smoke failed: %s' % (vlen, (r3.stdout + r3.stderr)[-400:]))
    # v1.2: the NaN test of the repair variants: vmfne(v, v) (the same address twice) then vfmerge with the NaN scalar
    N4 = vlen // 8
    caller3 = hdr + r'''
void kern3(const float *in, float nanv)
/*@ With (X : list fp32) (vf : Z -> Z)
    Require vsl_ok(%d, vf) && FloatArray::full(in, %d, X)
    Ensure FloatArray::full(in@pre, %d, X) */
{
  vfloat32m4_t v, r;
  vbool8_t m;
  size_t vl = __riscv_vsetvl_e32m4(%d) /*@ where vf = vf */;
  qcp_p_vle32_v_f32m4(&v, in, vl);
  qcp_p_vmfne_vv_f32m4_b8(&m, &v, &v, vl);
  qcp_p_vfmerge_vfm_f32m4(&r, &v, nanv, &m, vl);
}
''' % (N4, N4, N4, N4)
    open(os.path.join(d, 'kern3.c'), 'w').write(caller3)
    r4 = subprocess.run([ENV, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + os.path.join(d, 'kern3.c'),
                         '--coq-output-dir=' + os.path.join(d, 'out4'), '--coq-logic-path=Kern3%d' % vlen], capture_output=True, text=True, timeout=900)
    ok4 = 'Successfully finished symbolic execution' in (r4.stdout + r4.stderr)
    if not ok4:
        errors.append('vlen %d: self-compare (vmfne v v) + vfmerge caller smoke failed: %s' % (vlen, (r4.stdout + r4.stderr)[-400:]))
    # v1.6: execute new arithmetic, aliased _mu, undefined/set/store and signed-stride calls.
    N8 = vlen // 4
    N2 = vlen // 16
    units = {
      'integer': hdr + r'''
void e1_integer(const int *in, int8_t *out)
/*@ With (X : list Z)
    Require IntArray::full(in, @N@, X) * CharArray::undef_full(out, @N@)
    Ensure exists Y, IntArray::full(in@pre, @N@, X) * CharArray::full(out@pre, @N@, Y) */
{
    vint32m8_t a, bias, acc, acc2;
    vint16m4_t h;
    vint8m2_t b;
    qcp_p_vle32_v_i32m8(&a, in, @N@);
    qcp_p_vmv_v_x_i32m8(&bias, 12, @N@);
    qcp_p_vmadd_vx_i32m8(&acc, &a, 17, &bias, @N@);
    qcp_p_vmacc_vx_i32m8(&acc2, &acc, -9, &bias, @N@);
    qcp_p_vnclip_wx_i16m4(&h, &acc2, 13, 0, @N@);
    qcp_p_vnclip_wx_i8m2(&b, &h, 0, 2, @N@);
    qcp_p_vse8_v_i8m2(out, &b, @N@);
}
'''.replace('@N@',str(N8)),
      'mu': hdr + r'''
void e1_mu(const float *in)
/*@ With (X : list fp32)
    Require FloatArray::full(in, @N@, X)
    Ensure FloatArray::full(in@pre, @N@, X) */
{
    vfloat32m8_t a, rounded, r;
    vint32m8_t ai, absi, i;
    vbool4_t m;
    qcp_p_vle32_v_f32m8(&a, in, @N@);
    qcp_p_vreinterpret_v_f32m8_i32m8(&ai, &a);
    qcp_p_vand_vx_i32m8(&absi, &ai, 2147483647, @N@);
    qcp_p_vmsle_vx_i32m8_b4(&m, &absi, 1258291200, @N@);
    qcp_p_vfcvt_x_f_v_i32m8(&i, &a, @N@);
    qcp_p_vfcvt_f_x_v_f32m8(&rounded, &i, @N@);
    qcp_p_vfsgnj_vv_f32m8_mu(&r, &m, &a, &rounded, &a, @N@);
}
'''.replace('@N@',str(N8)),
      'tuple': hdr + r'''
void e1_tuple(uint32_t *out)
/*@ Require UIntArray::undef_full(out, @NN@)
    Ensure exists Y, UIntArray::full(out@pre, @NN@, Y) */
{
    vuint32m2x2_t a, b, c;
    vuint32m2_t x, y;
    qcp_p_vundefined_u32m2x2(&a);
    qcp_p_vmv_v_x_u32m2(&x, 123, @N@);
    qcp_p_vmv_v_x_u32m2(&y, 456, @N@);
    qcp_p_vset_v_u32m2_u32m2x2(&b, &a, 0, &x);
    qcp_p_vset_v_u32m2_u32m2x2(&c, &b, 1, &y);
    qcp_p_vsseg2e32_v_u32m2x2(out, &c, @N@);
}
'''.replace('@NN@','2 * '+str(N2)).replace('@N@',str(N2)),
      'strided': hdr + r'''
void e1_strided(const uint32_t *in, long long stride)
/*@ With (b : Z) (n : Z) (X : list Z)
    Require b <= (size_t)in && (size_t)in + rv_stride_width(4, @N@) <= b+4*n &&
        b <= (size_t)in + rv_stride_last(@N@, stride) &&
        (size_t)in + rv_stride_last(@N@, stride) + rv_stride_width(4, @N@) <= b+4*n && UIntArray::full(b,n,X)
    Ensure UIntArray::full(b,n,X) */
{
    vuint32m2x4_t t;
    vuint32m2_t x;
    qcp_p_vlsseg4e32_v_u32m2x4(&t, in, stride, @N@) /*@ where b=b, n=n, L=X */;
    qcp_p_vget_v_u32m2x4_u32m2(&x, &t, 3);
}
'''.replace('@N@',str(N2))
    }
    # v1.7.0 additions: each unit calls the new contracts in the way the requesting kernels do and must go through symbolic execution
    units170 = {
      'v170_qu8': hdr + r"""
void e170_qu8(const uint8_t *in, uint8_t *out)
/*@ With (X : list Z)
    Require UCharArray::full(in, @N8@, X) * UCharArray::undef_full(out, @N8@)
    Ensure exists Y, UCharArray::full(in@pre, @N8@, X) * UCharArray::full(out@pre, @N8@, Y) */
{
    vuint8m1_t va, r;
    vuint32m4_t z;
    vint32m4_t zi, d, bc;
    vint16m2_t h, hm;
    vuint16m2_t hu;
    qcp_p_vle8_v_u8m1(&va, in, @N8@);
    qcp_p_vzext_vf4_u32m4(&z, &va, @N8@);
    qcp_p_vreinterpret_v_u32m4_i32m4(&zi, &z);
    qcp_p_vmv_v_x_i32m4(&bc, 77, @N8@);
    qcp_p_vsub_vx_i32m4(&d, &zi, 5, @N8@);
    qcp_p_vnclip_wx_i16m2(&h, &d, 0, 0, @N8@);
    qcp_p_vmax_vx_i16m2(&hm, &h, 0, @N8@);
    qcp_p_vreinterpret_v_i16m2_u16m2(&hu, &hm);
    qcp_p_vnclipu_wx_u8m1(&r, &hu, 0, 0, @N8@);
    qcp_p_vse8_v_u8m1(out, &r, @N8@);
}
""".replace('@N8@', str(vlen // 8)),
      'v170_f32m1': hdr + r"""
void e170_f32m1(const float *in, const float *in2, float *out)
/*@ With (X : list fp32) (X2 : list fp32)
    Require FloatArray::full(in, @N4@, X) * FloatArray::full(in2, @N4@, X2) * FloatArray::undef_full(out, @N4@)
    Ensure exists Y, FloatArray::full(in@pre, @N4@, X) * FloatArray::full(in2@pre, @N4@, X2) * FloatArray::full(out@pre, @N4@, Y) */
{
    vfloat32m1_t a, b, m, s;
    qcp_p_vle32_v_f32m1(&a, in, @N4@) /*@ where b = in, n = @N4@, L = X */;
    qcp_p_vle32_v_f32m1(&b, in2, @N4@) /*@ where b = in2, n = @N4@, L = X2 */;
    qcp_p_vfmul_vv_f32m1(&m, &a, &b, @N4@);
    qcp_p_vfadd_vv_f32m1(&s, &m, &b, @N4@);
    qcp_p_vse32_v_f32m1(out, &s, @N4@);
}
""".replace('@N4@', str(vlen // 32)),
      'v170_bytes': hdr + r"""
void e170_bytes(uint8_t *out)
/*@ Require UCharArray::undef_full(out, @NB@)
    Ensure exists Y, UCharArray::full(out@pre, @NB@, Y) */
{
    vuint32m8_t p;
    vuint8m8_t q;
    qcp_p_vmv_v_x_u32m8(&p, 16909060, @NW@);
    qcp_p_vreinterpret_v_u32m8_u8m8(&q, &p);
    qcp_p_vse8_v_u8m8(out, &q, @NB@);
}
""".replace('@NB@', str(vlen)).replace('@NW@', str(vlen // 4)),
      'v170_max': hdr + r"""
void e170_max(const int8_t *a, const int8_t *b, int8_t *o, const uint8_t *ua, const uint8_t *ub, uint8_t *uo)
/*@ With (A : list Z) (B : list Z) (UA : list Z) (UB : list Z)
    Require CharArray::full(a, @NM@, A) * CharArray::full(b, @NM@, B) * CharArray::undef_full(o, @NM@) *
            UCharArray::full(ua, @NM@, UA) * UCharArray::full(ub, @NM@, UB) * UCharArray::undef_full(uo, @NM@)
    Ensure exists Y, exists UY, CharArray::full(a@pre, @NM@, A) * CharArray::full(b@pre, @NM@, B) * CharArray::full(o@pre, @NM@, Y) *
            UCharArray::full(ua@pre, @NM@, UA) * UCharArray::full(ub@pre, @NM@, UB) * UCharArray::full(uo@pre, @NM@, UY) */
{
    vint8m2_t x, y, m;
    vuint8m2_t ux, uy, um;
    qcp_p_vle8_v_i8m2(&x, a, @NM@) /*@ where b = a, n = @NM@, L = A */;
    qcp_p_vle8_v_i8m2(&y, b, @NM@) /*@ where b = b, n = @NM@, L = B */;
    qcp_p_vmax_vv_i8m2(&m, &x, &y, @NM@);
    qcp_p_vse8_v_i8m2(o, &m, @NM@);
    qcp_p_vle8_v_u8m2(&ux, ua, @NM@) /*@ where b = ua, n = @NM@, L = UA */;
    qcp_p_vle8_v_u8m2(&uy, ub, @NM@) /*@ where b = ub, n = @NM@, L = UB */;
    qcp_p_vmaxu_vv_u8m2(&um, &ux, &uy, @NM@);
    qcp_p_vse8_v_u8m2(uo, &um, @NM@);
}
""".replace('@NM@', str(vlen // 4)),
    }
    sliced_hdr = open(os.path.join(lib, 'rvv_sliced_contracts_vlen%d.h' % vlen)).read()
    N16 = vlen // 16
    def u16(name, flavour):
        # typed (UShortArray) or byte (UCharArray) memory flavour of the SEW 16 strided segment load + vget + store
        mp, sz = ('UShortArray', 2) if flavour == 'typed' else ('UCharArray', 1)
        suffix = '' if flavour == 'typed' else '_bytes'
        return hdr + r"""
void @NAME@(const uint16_t *in, long long stride, uint16_t *out)
/*@ With (b : Z) (n : Z) (X : list Z)
    Require b <= (size_t)in && (size_t)in + rv_stride_widthE(2, 3, @N@) <= b + @SZ@ * n &&
        b <= (size_t)in + rv_stride_last(@N@, stride) &&
        (size_t)in + rv_stride_last(@N@, stride) + rv_stride_widthE(2, 3, @N@) <= b + @SZ@ * n &&
        @MP@::full(b, n, X) * UShortArray::undef_full(out, @N@)
    Ensure exists Y, @MP@::full(b, n, X) * UShortArray::full(out@pre, @N@, Y) */
{
    vuint16m1x3_t t;
    vuint16m1_t x;
    qcp_p_vlsseg3e16_v_u16m1x3@SUF@(&t, in, stride, @N@) /*@ where b = b, n = n, L = X */;
    qcp_p_vget_v_u16m1x3_u16m1(&x, &t, 2);
    qcp_p_vse16_v_u16m1(out, &x, @N@);
}
""".replace('@NAME@', name).replace('@N@', str(N16)).replace('@SZ@', str(sz)).replace('@MP@', mp).replace('@SUF@', suffix)
    units170.update({
      'v170_u16_typed': u16('e170_u16t', 'typed'),
      'v170_u16_bytes': u16('e170_u16b', 'bytes'),
      'v170_seg8': hdr + sliced_hdr + r"""
void e170_seg8(const uint8_t *in, uint8_t *out)
/*@ With (b : Z) (n : Z) (X : list Z)
    Require b <= (size_t)in && (size_t)in - b + 8 * @N@ <= n && UCharArray::full(b, n, X) * rv_sliced_undef((size_t)out, 64, @N@, 8)
    Ensure exists Y, UCharArray::full(b, n, X) * rv_sliced_full((size_t)out@pre, 64, @N@, 8, Y) */
{
    vuint8m1x8_t t;
    qcp_p_vlseg8e8_v_u8m1x8(&t, in, @N@);
    qcp_p_vssseg8e8_v_u8m1x8(out, 64, &t, @N@);
}
""".replace('@N@', str(vlen // 8)),
      'v172_bias': hdr + r"""
void e172_bias(const uint32_t *in, uint8_t *out)
/*@ With (X : list Z)
    Require UIntArray::full(in, @NW@, X) * UCharArray::undef_full(out, @NB@)
    Ensure exists Y, UIntArray::full(in@pre, @NW@, X) * UCharArray::full(out@pre, @NB@, Y) */
{
    vuint32m2_t v;
    vuint8m2_t b;
    qcp_p_vle32_v_u32m2(&v, in, @NW@) /*@ where b = in, n = @NW@, L = X */;
    qcp_p_vreinterpret_v_u32m2_u8m2(&b, &v);
    qcp_p_vse8_v_u8m2(out, &b, @NB@);
}
""".replace('@NW@', str(vlen // 16)).replace('@NB@', str(vlen // 4)),
      'v170_misc': hdr + r"""
void e170_misc(const uint8_t *in, uint8_t *out, uint8_t *out3, long long stride)
/*@ With (b : Z) (n : Z) (X : list Z)
    Require b <= (size_t)in && (size_t)in - b + 3 <= n &&
            (size_t)in + rv_stride_widthE(1, 3, @N@) <= b + 1 * n && b <= (size_t)in + rv_stride_last(@N@, stride) &&
            (size_t)in + rv_stride_last(@N@, stride) + rv_stride_widthE(1, 3, @N@) <= b + 1 * n &&
            UCharArray::full(b, n, X) * UCharArray::undef_full(out, @N@) *
            UCharArray::undef_full(out3, 3 * @N@)
    Ensure exists Y, exists Y3, UCharArray::full(b, n, X) * UCharArray::full(out@pre, @N@, Y) * UCharArray::full(out3@pre, 3 * @N@, Y3) */
{
    vuint8m1_t p, q, w;
    vuint8m2_t z;
    vuint8m1x3_t t;
    qcp_p_vmv_v_x_u8m1(&p, 7, @N@);
    qcp_p_vle8_v_u8m1_tu(&q, &p, in, 3) /*@ where b = b, n = n, L = X */;
    qcp_p_vse8_v_u8m1(out, &q, @N@);
    qcp_p_vlsseg3e8_v_u8m1x3(&t, in, stride, @N@) /*@ where b = b, n = n, L = X */;
    qcp_p_vsseg3e8_v_u8m1x3(out3, &t, @N@);
    qcp_p_vmv_v_x_u8m2(&z, 0, @N@);
}
""".replace('@N@', str(vlen // 8)),
    })
    units.update(units170)
    v16_outcomes = {}
    for label, unit in units.items():
        fn = os.path.join(d, 'v16_'+label+'.c')
        open(fn,'w').write(unit)
        cmd = [ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
               '--input-file='+fn,'--coq-output-dir='+os.path.join(d,'v16_'+label),'--coq-logic-path=V16'+label+str(vlen)]
        rr = subprocess.run(cmd,capture_output=True,text=True,timeout=900)
        log=rr.stdout+rr.stderr
        open(os.path.join(d,'v16_'+label+'.log'),'w').write(log)
        v16_outcomes[label] = (rr.returncode == 0 and 'Successfully finished symbolic execution' in log)
        if not v16_outcomes[label]:
            errors.append('vlen %d v16 %s: %s' % (vlen,label,log[-400:]))
    res[vlen] = dict(v16_callers=v16_outcomes, trivial_unit_rc=r.returncode, caller_reaches_store_only_failing_on_array_split=ok2, vsetvlmax_vlseg6_vget_caller_symbolic_execution=ok3,
                     self_compare_vmfne_vfmerge_caller_symbolic_execution=ok4)
    if not ok1:
        errors.append('vlen %d: QCP rejects the header: %s' % (vlen, (r.stdout + r.stderr)[-400:]))
    if not ok2:
        errors.append('vlen %d: caller smoke: unexpected QCP outcome: %s' % (vlen, msg[-400:]))
print(json.dumps(dict(result=res, errors=errors)))
sys.exit(1 if errors else 0)
