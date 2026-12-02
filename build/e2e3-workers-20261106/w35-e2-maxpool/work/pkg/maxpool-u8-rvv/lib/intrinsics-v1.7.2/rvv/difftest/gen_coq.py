"""Coq data + checker files for the RVV differential test (imported by run_dt.py)."""
import re
from gen_difftest import OPS, SIGS, parse_sig, reg_info, is_reg, MEM, MASKS


def zl(xs):
    return '[' + '; '.join(str(x) for x in xs) + ']'


def zl2(xss):
    return '[' + '; '.join(zl(x) for x in xss) + ']'


def coq_call(n, N):
    """Coq expression (over the pattern variables vl, regs, sc) of the named list function for operation n; returns (expr, kind)"""
    spec = OPS[n]
    sh = spec['shape']
    ret, nm, ps = parse_sig(SIGS[n])
    dest = ps[0] if ret == 'void' and ps[0]['ptr'] and is_reg(ps[0]['ctype']) else None
    fn = spec.get('fn')
    inputs = ps[(1 if dest else 0):]
    regidx, scidx, kind = {}, {}, 0
    ri = si = 0
    for p in inputs:
        if p['ptr'] and is_reg(p['ctype']):
            regidx[p['name']] = ri; ri += 1
        elif p is inputs[-1] and p['ctype'] == 'size_t' and sh != 'vget':
            pass
        else:
            scidx[p['name']] = si; si += 1
    if sh in ('map', 'cmpself'):
        toks = []
        for t in spec['order']:
            if t == 'N':
                toks.append(str(N))
            else:
                p = 'qcp_' + t
                if p in regidx:
                    toks.append('(nth %d regs nil)' % regidx[p])
                elif p in scidx:
                    toks.append('(nth %d sc 0)' % scidx[p])
                else:
                    toks.append('vl')
        return '%s %s' % (fn, ' '.join(toks)), 'prefix'
    if sh == 'vget': return fn+' '+str(N)+' (nth 0 sc 0) (nth 0 regs nil)', 'all'
    if sh == 'copy': return '(nth 0 regs nil)', 'all'
    if sh == 'mu':
        return fn+' vl (nth 0 regs nil) (nth 1 regs nil) (nth 2 regs nil)', 'prefix'
    if sh == 'vset':
        return fn+' '+str(N//2)+' (nth 0 sc 0) (nth 0 regs nil) (nth 1 regs nil)', 'all'
    if sh == 'tu':
        return '%s vl (nth 0 regs nil) (nth 2 regs nil)' % fn, 'all'
    if sh == 'whole':
        return '%s (nth 0 regs nil)' % fn, 'all'
    if sh == 'red':
        return '[%s vl (nth 0 regs nil) (Znth 0 (nth 1 regs nil) 0)]' % fn, 'one'
    if sh == 'fred':
        return '[%s (vsl_tab vl) (nth 0 regs nil) (Znth 0 (nth 1 regs nil) 0)]' % fn, 'one'
    if sh == 'xs':
        return '[%s (nth 0 regs nil)]' % fn, 'one'
    if sh == 'fs':
        return '[Znth 0 (nth 0 regs nil) 0]', 'one'
    raise ValueError(n)


def op_file(n, vlen, cases, outs, vsl_table=None):
    """cases: list of case dicts of operation n; outs: list of output token lists (lanes or scalars)"""
    spec = OPS[n]
    sh = spec['shape']
    ret, nm, ps = parse_sig(SIGS[n])
    H = ('(* GENERATED differential-test data + checker (lib/rvv/difftest).  The lists below are what the REAL instruction %s produced\n'
         '   (qemu-riscv64, VLEN %d); the Lemma evaluates the named Coq function of RvvModel.v on the same inputs and compares bit for bit. *)\n'
         'From Coq Require Import ZArith List Bool.\nFrom AUXLib Require Import ListLib.\nFrom SimpleC.SL Require Import FloatLib.\n'
         'From VektoRvv Require Import RvvModel DiffLib.\nImport ListNotations.\nLocal Open Scope Z_scope.\n' % (n, vlen))
    if sh == 'vsetvl':
        N = vlen * spec['lmul'] // spec['sew']
        body = 'Definition cases : list (Z * Z) := %s.\n' % ('[' + '; '.join('(%d, %d)' % (c['avl'], int(o[0])) for c, o in zip(cases, outs)) + ']')
        body += 'Lemma ok : forallb (fun c => vsetvl_relb %d (fst c) (snd c)) cases = true.\nProof. vm_compute. reflexivity. Qed.\n' % N
        return H + body, len(cases)
    if sh == 'vsetvlmax':
        N = vlen * spec['lmul'] // spec['sew']
        body = 'Definition cases : list Z := %s.\n' % zl([int(o[0]) for o in outs])
        body += 'Lemma ok : forallb (fun v => v =? %d) cases = true.\nProof. vm_compute. reflexivity. Qed.\n' % N
        return H + body, len(cases)
    if sh in ('sstore','strided','sseg','undefined'): return v16_mem_file(n,vlen,cases,outs,H)
    if sh in ('stridedE', 'lsegU', 'ssegE', 'vstoreB', 'sliced', 'tuload'): return v17_file(n, vlen, cases, outs, H)
    if sh == 'lseg6':
        return lseg_file(n, vlen, cases, outs, H)
    if sh in ('load', 'gather', 'store'):
        return mem_file(n, vlen, cases, outs, H)
    dest = ps[0] if ret == 'void' and ps[0]['ptr'] and is_reg(ps[0]['ctype']) else None
    N = reg_info(dest['ctype'], vlen)[2] if dest else None
    if sh in ('red', 'fred'):
        N = reg_info(ps[1]['ctype'], vlen)[2]
    expr, kind = coq_call(n, N)
    rows = []
    for c, o in zip(cases, outs):
        vl = c['vl']
        if kind == 'prefix':
            exp = o[:vl]
        elif kind == 'all':
            exp = o
        else:
            exp = [o[0]]
        rows.append('(%d, %s, %s, %s)' % (vl, zl2(c['regs']), zl(c['scalars']), zl(exp)))
    body = 'Definition cases : list (Z * list (list Z) * list Z * list Z) := [\n' + ';\n'.join(rows) + '].\n'
    if sh == 'fred':
        body = 'Definition vsl_tab (a : Z) : Z := %s.\n' % vsl_table + body
    body += ('Definition chk (c : Z * list (list Z) * list Z * list Z) : bool :=\n  let \'(vl, regs, sc, exp) := c in zl_eqb (%s) exp.\n'
             'Lemma ok : forallb chk cases = true.\nProof. vm_compute. reflexivity. Qed.\n' % expr)
    return H + body, len(cases)


def mem_file(n, vlen, cases, outs, H):
    spec = OPS[n]
    sh = spec['shape']
    ret, nm, ps = parse_sig(SIGS[n])
    fn = spec['fn']
    rows = []
    if sh == 'load':
        et = MEM[ps[1]['ctype']][2]
        for c, o in zip(cases, outs):
            rows.append('(%d, %d, %s, %s)' % (c['vl'], c['k'], zl(c['mem']), zl(o[:c['vl']])))
        mem = 'map of32 (sublist k (Zlength m) m)' if et == 'fp32' else 'sublist k (Zlength m) m'
        # memory values: float memory as bit patterns, int8 memory signed (as printed from int8_t is unsigned; convert in data)
        body = 'Definition cases : list (Z * Z * list Z * list Z) := [\n' + ';\n'.join(rows) + '].\n'
        body += ('Definition chk (c : Z * Z * list Z * list Z) : bool :=\n  let \'(vl, k, m, exp) := c in zl_eqb (%s vl (%s)) exp.\n' % (fn, mem))
    elif sh == 'gather':
        for c, o in zip(cases, outs):
            rows.append('(%d, %d, %s, %s, %s)' % (c['vl'], c['k'], zl(c['mem']), zl(c['regs'][0]), zl(o[:c['vl']])))
        body = 'Definition cases : list (Z * Z * list Z * list Z * list Z) := [\n' + ';\n'.join(rows) + '].\n'
        body += ('Definition chk (c : Z * Z * list Z * list Z * list Z) : bool :=\n  let \'(vl, k, m, x, exp) := c in zl_eqb (%s vl (sublist k (Zlength m) m) x) exp.\n' % fn)
    else:
        et = MEM[ps[0]['ctype']][2]
        conv = {'rv_vse_f32_list': 'map bits32 (rv_vse_f32_list vl V)', 'rv_vse_s8_list': 'map u8 (rv_vse_s8_list vl V)',
                'rv_vse_u8_list': 'rv_vse_u8_list vl V', 'rv_vse_u32_list': 'rv_vse_u32_list vl V', 'rv_vse_u16_list':'rv_vse_u16_list vl V', 'rv_vse_s32_list':'map u32 (rv_vse_s32_list vl V)', 'rv_vse_u64_list':'rv_vse_u64_list vl V'}[fn]
        for c, o in zip(cases, outs):
            rows.append('(%d, %s, %s)' % (c['vl'], zl(c['regs'][0]), zl(o[:c['vl']])))
        body = 'Definition cases : list (Z * list Z * list Z) := [\n' + ';\n'.join(rows) + '].\n'
        body += ('Definition chk (c : Z * list Z * list Z) : bool :=\n  let \'(vl, V, exp) := c in zl_eqb (%s) exp.\n' % conv)
    body += 'Lemma ok : forallb chk cases = true.\nProof. vm_compute. reflexivity. Qed.\n'
    return H + body, len(cases)


def lseg_file(n, vlen, cases, outs, H):
    """segment load: the hardware result is the six components (N lanes each, printed one after the other); the Coq check evaluates the
    library tuple model (tail T = zeros: only the active prefix is defined) and extracts every component with the library's vget"""
    N = vlen // 32
    rows = []
    for c, o in zip(cases, outs):
        vl = c['vl']
        rows.append('(%d, %d, %s, %s)' % (vl, c['k'], zl(c['mem']), zl2([o[kk * N: kk * N + vl] for kk in range(6)])))
    body = 'Definition cases : list (Z * Z * list Z * list (list Z)) := [\n' + ';\n'.join(rows) + '].\n'
    body += ('Definition chk (c : Z * Z * list Z * list (list Z)) : bool :=\n  let \'(vl, k, m, ex) := c in\n'
             '  forallb (fun kk => zl_eqb (sublist 0 vl (rv_vget_list %d kk (rv_vlseg6_list %d vl (map of32 (sublist k (Zlength m) m)) (repeat 0 (Z.to_nat (6 * (%d - vl))))))) (nth (Z.to_nat kk) ex nil))\n'
             '    [0; 1; 2; 3; 4; 5].\n' % (N, N, N))
    body += 'Lemma ok : forallb chk cases = true.\nProof. vm_compute. reflexivity. Qed.\n'
    return H + body, len(cases)

def v16_mem_file(n,vlen,cases,outs,H):
    sh=OPS[n]['shape']; N=vlen//16; nf=OPS[n].get('nf',2)
    if sh=='sstore':
        rows=['(%d,%d,%d,%s,%s,%s)' % (c['vl'],c['k'],c['stride'],zl(c['regs'][0]),zl(c['mem']),zl(o)) for c,o in zip(cases,outs)]
        body='Definition cases : list (Z*Z*Z*list Z*list Z*list Z) := [\n'+';\n'.join(rows)+'].\n'
        stride='rv_decode_ustride s' if OPS[n].get('unsigned_stride') else 's'
        body+="Definition chk (c : Z*Z*Z*list Z*list Z*list Z) := let '(vl,k,s,A,L,T) := c in rv_vsse32_check vl k ("+stride+") A L T.\n"
    elif sh=='strided':
        rows=[]
        for c,o in zip(cases,outs):
            rows.append('(%d,%d,%d,%s,%s)' % (c['vl'],c['k'],c['stride'],zl(c['mem']),zl2([o[k*N:k*N+c['vl']] for k in range(nf)])))
        body='Definition cases : list (Z*Z*Z*list Z*list (list Z)) := [\n'+';\n'.join(rows)+'].\n'
        body+=('Definition chk (c : Z*Z*Z*list Z*list (list Z)) := let \'(vl,k,s,m,ex) := c in\n'
               ' forallb (fun kk => zl_eqb (sublist 0 vl (rv_vget_list %d kk (%s %d %d vl k s m (repeat 0 (Z.to_nat (%d*(%d-vl))))))) (nth (Z.to_nat kk) ex nil)) %s.\n' % (N,OPS[n]['fn'],nf,N,nf,N,zl(list(range(nf)))))
    else:
        rows=['(%d,%s,%s)' % (c['vl'],zl(c['regs'][0]),zl(o[:2*c['vl']] if sh=='sseg' else o)) for c,o in zip(cases,outs)]
        body='Definition cases : list (Z*list Z*list Z) := [\n'+';\n'.join(rows)+'].\n'
        expr=f'rv_vsseg_list 2 {N} vl A' if sh=='sseg' else f'rv_vset_list {N} 1 (rv_vset_list {N} 0 (rv_vundefined (repeat 0 {2*N})) (sublist 0 {N} A)) (sublist {N} {2*N} A)'
        body+="Definition chk (c : Z*list Z*list Z) := let '(vl,A,ex) := c in zl_eqb ("+expr+") ex.\n"
    return H+body+'Lemma ok : forallb chk cases = true.\nProof. vm_compute. reflexivity. Qed.\n',len(cases)


def v17_file(n, vlen, cases, outs, H):
    spec = OPS[n]; sh = spec['shape']; ret, nm, ps = parse_sig(SIGS[n])
    if sh in ('stridedE', 'lsegU'):
        E, Cc, nf = spec['E'], spec['C'], spec['nf']; NT = reg_info(ps[0]['ctype'], vlen)[2]; N = NT // nf
        rows = []
        for c, o in zip(cases, outs):
            rows.append('(%d,%d,%d,%s,%s)' % (c['vl'], c['k'], c.get('stride', E * nf), zl(c['mem']), zl2([o[k * N:k * N + c['vl']] for k in range(nf)])))
        body = 'Definition cases : list (Z*Z*Z*list Z*list (list Z)) := [\n' + ';\n'.join(rows) + '].\n'
        fn = spec['fn']
        if sh == 'lsegU':
            call = '%s %d %d %d %d vl k %d m (repeat 0 (Z.to_nat (%d*(%d-vl))))' % (fn, Cc, E, nf, N, E * nf, nf, N)
        else:
            call = '%s %d %d %d %d vl k s m (repeat 0 (Z.to_nat (%d*(%d-vl))))' % (fn, Cc, E, nf, N, nf, N)
        body += ("Definition chk (c : Z*Z*Z*list Z*list (list Z)) := let '(vl,k,s,m,ex) := c in\n"
                 " forallb (fun kk => zl_eqb (sublist 0 vl (rv_vget_list %d kk (%s))) (nth (Z.to_nat kk) ex nil)) %s.\n" % (N, call, zl(list(range(nf)))))
    elif sh == 'ssegE':
        nf = spec['nf']; N = reg_info(ps[1]['ctype'], vlen)[2] // nf
        rows = ['(%d,%s,%s)' % (c['vl'], zl(c['regs'][0]), zl(o[:nf * c['vl']])) for c, o in zip(cases, outs)]
        body = 'Definition cases : list (Z*list Z*list Z) := [\n' + ';\n'.join(rows) + '].\n'
        body += "Definition chk (c : Z*list Z*list Z) := let '(vl,A,ex) := c in zl_eqb (rv_vsseg_list %d %d vl A) ex.\n" % (nf, N)
    elif sh == 'vstoreB':
        E = spec['E']
        rows = ['(%d,%s,%s)' % (c['vl'], zl(c['regs'][0]), zl(o[:E * c['vl']])) for c, o in zip(cases, outs)]
        body = 'Definition cases : list (Z*list Z*list Z) := [\n' + ';\n'.join(rows) + '].\n'
        body += "Definition chk (c : Z*list Z*list Z) := let '(vl,V,ex) := c in zl_eqb (rv_vse_bytes_list %d vl V) ex.\n" % E
    elif sh == 'sliced':
        nf = spec['nf']; N = reg_info(ps[2]['ctype'], vlen)[2] // nf
        rows = ['(%d,%d,%d,%s,%s,%s)' % (c['vl'], c['k'], c['stride'], zl(c['regs'][0]), zl(c['mem']), zl(o)) for c, o in zip(cases, outs)]
        body = 'Definition cases : list (Z*Z*Z*list Z*list Z*list Z) := [\n' + ';\n'.join(rows) + '].\n'
        body += ("Definition chk (c : Z*Z*Z*list Z*list Z*list Z) := let '(vl,k,s,A,L,ex) := c in\n"
                 "  zl_eqb (rv_sliced_write %d s k vl (rv_vsseg_list %d %d vl A) L) ex.\n" % (nf, nf, N))
    else:
        N = reg_info(ps[0]['ctype'], vlen)[2]
        rows = ['(%d,%d,%s,%s,%s)' % (c['vl'], c['k'], zl(c['regs'][0]), zl(c['mem']), zl(o)) for c, o in zip(cases, outs)]
        body = 'Definition cases : list (Z*Z*list Z*list Z*list Z) := [\n' + ';\n'.join(rows) + '].\n'
        body += ("Definition chk (c : Z*Z*list Z*list Z*list Z) := let '(vl,k,M,m,ex) := c in\n"
                 "  zl_eqb (rv_vle_u8_tu_list vl M (sublist k (Zlength m) m)) ex.\n")
    return H + body + 'Lemma ok : forallb chk cases = true.\nProof. vm_compute. reflexivity. Qed.\n', len(cases)
