#!/usr/bin/env python3
"""Build inventory.json for the RVV + HVX intrinsic contracts of the 16 approved packages (read-only inputs).

Input : logs/contracts_raw.json (tools/extract_contracts.py)
Output: inventory.json
For every (isa, function): per package the contract text (normalized), file, line, file sha256, the named Coq
functions of the contract and where they are defined (Coq files of the same package), and the difftest coverage
(curated in DIFFTEST below from the harness sources / summary files; each entry says where the number comes from).
"""
import collections, hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
RAW = os.path.join(HERE, '..', 'logs', 'contracts_raw.json')
OUT = os.path.join(HERE, '..', 'inventory.json')

PKGROOT = {'W04': 'w04-e3-s8rmax/work/pkg-v3', 'W06': 'w06-e2-x8lut/work/pkg-v3', 'W07': 'w07-e2-qs8vprelu/work/pkg-v3',
           'W08': 'w08-e2-f32ibilinear/work/pkg-v3', 'W09': 'w09-e2-f32velu/work',
           'W10': 'w10-e2-f32vsigmoid/work/f32-vsigmoid-v3', 'W14': 'w14-e3-f32rmax/work/pkg-v3',
           'W15': 'w15-e3-vcopysign/work/relocate-test', 'W17': 'w17-e3-rminmax-family/work/pkg-v3',
           'W22': 'w22-e3-f32qs8cvt/work/pkg-v3'}
SKIP = ('/runs/', '/scratch/', '/dev/', '/run/', '/out/', '/logs/', '/.build/', '/build/', '/probe/', '/tools-vendor/',
        '/run-final', '/tool/', '/tools/', '/target-gen/', '/rechecks/')

# identifiers that look like function applications in contracts but are not "named Coq lane functions"
STRUCTURAL = {'app', 'sublist', 'Znth', 'cons', 'repeat_Z', 'Zlength', 'replace_Znth', 'exists', 'sizeof', 'store',
              'undef_store', 'qcp_assert', 'if', 'while', 'for', 'return', 'With', 'Require', 'Ensure'}

# ---- difftest coverage, curated from the harnesses (see 'source' for where each number comes from) ------------------
# cases: number of (operation instances) executed per VLEN on the real instruction; special: classes covered by name in the
# harness source.  None = not determinable statically.
DT = {
    'W04': dict(harness=['proof/difftest/rvv_dt.c', 'proof/lib/difftest.py'], isa_env='qemu-riscv64 7.2, VLEN 128/256/512',
                compare='exact (integers)', special=dict(nan=False, inf=False, signed_zero=False, denormal=False,
                                                         int_boundary=True, note='edge[] = -128,-127,-2,-1,0,1,2,126,127 in 1/4 of lanes'),
                per_function={'vsetvl_e8m8': 'boundary avl 1..8, N-4..N+4, 2N-4..2N+4, 150 random, large (2^20,2^40,2^62,INT64_MAX): about 190',
                              'vmax_vv_i8m8_tu': '200 (vl in {0,N,1,N-1}+random)', 'vle8_v_i8m8': '200', 'vle8_v_i8m1 (vl=1)': '200',
                              'vmv_x_s_i8m1_i8': '200', 'vredmax': '300'},
                source='static count of rvv_dt.c loops'),
    'W06': dict(harness=['contracts/difftest/rvv/rvv_dt.c', 'contracts/difftest/rvv/run_rvv_dt.py', 'contracts/difftest/hvx_*.c'],
                isa_env='RVV: qemu-riscv64 VLEN 128/256/512; HVX: qemu-hexagon 7.2 -cpu v67 (HVX v66 intrinsics, 128 B)',
                compare='exact (integers/bytes)', special=dict(nan=False, inf=False, signed_zero=False, denormal=False,
                                                              int_boundary=True, note='bytes: identity table, random; vl sweep'),
                per_function={'vsetvl_e8m8/vle8/vse8/vluxei8': '8 reps x |avls| (see rvv_dt.c)', 'hvx vror/vshuff/vlut32/vlut32or/vtable/block': 'hvx_*.c: 40..60 compositions per file; coverage.json lists function groups'},
                source='static reading of rvv_dt.c, hvx_block.c, coverage.json'),
    'W07': dict(harness=['difftest/rvv/hw.c', 'difftest/rvv/run.py'], isa_env='qemu-riscv64 7.2, VLEN 128/256/512',
                compare='integers exact; arithmetic float (vfmul/vfadd/vfmax/vfmin) NaN-equal (any NaN); vfmv/vfmerge/vfcvt exact',
                special=dict(nan=True, inf=True, signed_zero=True, denormal=True, int_boundary=True, note='gl() generator; only 24 random vectors per function and VLEN'),
                per_function={k: '24 vectors x L lanes per VLEN (ledger difftest.rvv_cases = 24)' for k in
                              ['vsetvl', 'vsext', 'vsub', 'vmul', 'vmslt', 'vmerge', 'vfmv', 'vfmerge', 'vfcvt', 'vfmul', 'vfmax', 'vfmin', 'vfadd', 'vnclip16', 'vnclip8', 'vle8', 'vse8']},
                source='ledger.json difftest; run.py --cases default 24'),
    'W08': dict(harness=['proof/difftest/rvv_dt.c', 'proof/lib/rvv_difftest.py', 'proof/difftest/README-rvv.md'],
                isa_env='qemu-riscv64 7.2, VLEN 128/256/512 (csrw frm,0)', compare='exact except: model NaN -> hardware any NaN',
                special=dict(nan=True, inf=True, signed_zero=True, denormal=True, int_boundary=False, note='38-value pool incl. sNaN/qNaN, 2^-24 ties; 7 random modes'),
                per_function={'vsetvl_e32m4': 'avl 0..3N+8 + 100 random + large', 'vle/vsub/vadd/vmulf/vse': 'vl 0..N x 12 reps x 7 modes + pool cartesian 38x38 + 150 full-width'},
                source='README-rvv.md'),
    'W09': dict(harness=['difftest/rvv_dt.c', 'difftest/run_difftest.py'], isa_env='qemu-riscv64 7.2 and 11.1.3, VLEN 128/256/512',
                compare='bit-exact for every function (incl. NaN bits)',
                special=dict(nan=True, inf=True, signed_zero=True, denormal=True, int_boundary=True, note='SPEC list of 30 patterns incl. sNaN 0x7f800001, 0x7fc00123'),
                per_function={k: '500 per (qemu, VLEN)' for k in ['vfmul_vf', 'vfmul_vv', 'vfsub_vf', 'vfmv_v_f', 'vfslide1up_vf', 'vfmacc_vf', 'vfmacc_vv', 'vfmadd_vf', 'vfmadd_vv', 'vfmsub_vf', 'vmflt_vf', 'vmslt_vx_i32', 'vfmerge_vfm', 'vmerge_vvm', 'vreinterpret_*', 'vsll_vx_u32', 'vand_vx_u32', 'vadd_vv_u32', 'vrgather_vv_f32', 'vle_vse']},
                source='difftest/final128/result.json (cases_per_fn 500, 22 functions, 11000 per VLEN and qemu); vsetvl 40 avl'),
    'W10': dict(harness=['difftest/rvv_ops.c', 'difftest/rvv_mem.c', 'difftest/gen_pool.py', 'proof/bridge/Lanes/DiffCheck.v'],
                isa_env='qemu-riscv64 7.2 and 11.1.3, VLEN 128/256/512 (six outputs identical)',
                compare='arithmetic: bits equal or both NaN (model has one canonical NaN); bitwise/compare/merge/shift/cast: exact incl. NaN',
                special=dict(nan=True, inf=True, signed_zero=True, denormal=True, int_boundary=True, note='40 special patterns all pairs (1600) + random; pool L=3200'),
                per_function={'vfadd_vv/vfmul_vv/vfdiv_vv': '3200 (checked in Coq)', 'vfadd_vf/vfsub_vf/vfrsub_vf/vfmul_vf/vmflt_vf/vfmerge_vfm': '38400 run, 4800 checked in Coq each',
                              'vor_vx': '19200/2400', 'vsll_vx': '28800/3600', 'vmslt_vx': '22400/2800', 'vmerge_vvm/reinterpret*': '3200',
                              'vsetvl': '136', 'vle32': '224 run/128 in Coq', 'vse32': '224/128'},
                source='proof/bridge/Lanes/difftest-summary.json and difftest-rvv-mem-summary.json'),
    'W14': dict(harness=['proof/difftest/rvv_dt.c', 'proof/difftest/pool.h', 'proof/lib/difftest.py'], isa_env='qemu-riscv64 7.2, VLEN 128/256/512',
                compare='exact (NaN bits: canonical 0x7fc00000 is modelled)',
                special=dict(nan=True, inf=True, signed_zero=True, denormal=True, int_boundary=False, note='34-value SPECIAL incl. sNaN, qNaN payloads; sign flips'),
                per_function={'vsetvl_e32m8': '4N+600', 'vle32_f32m8': '500', 'vle32_f32m1 (vl=1)': '400', 'vfmax_vv_f32m8_tu': '500', 'vfredmax': '800', 'vfmv_f_s': '400'},
                source='static count of rvv_dt.c loops'),
    'W15': dict(harness=['proof/difftest/hw_hvx.c', 'proof/difftest/run_hvx.py'], isa_env='qemu-hexagon-static 7.2 -cpu v67; the REAL xnn wrapper bodies of f32-hvx.h are executed',
                compare='exact (u32 lane patterns, bit-exact incl. NaN)',
                special=dict(nan=True, inf=True, signed_zero=True, denormal=True, int_boundary=True, note='SPECIAL list + random; every 4-byte alignment offset 0..31 for load/store'),
                per_function={'Q6_V_vsplat_R': 'SPECIAL + 60 random + 5 integer boundaries', 'and/or/abs': '300 each + SPECIAL pairs', 'loadu/load_tail/storeu/store_tail': '32 offsets x 8 (+ tail n 1..31)'},
                source='run_hvx.py case generation'),
    'W17': dict(harness=['lib/difftest/rvv_dt.c'], isa_env='qemu-riscv64 7.2, VLEN 128/256/512', compare='exact (integers)',
                special=dict(nan=False, inf=False, signed_zero=False, denormal=False, int_boundary=True, note='s8 and u8 variants; edge values'),
                per_function={'vmax/vmin(u)_vv_(i|u)8m8_tu': '200 per type', 'vle8_v_(i|u)8m8': '200 per type', 'vle8_(i|u)8m1 vl=1/vmv_x_s': '200 per type', 'vredmax/vredmin(u)': '300 per type', 'vsetvl_e8m8': '~190'},
                source='static count of rvv_dt.c loops (macro per signedness)'),
    'W22': dict(harness=['difftest/lane_ops.c', 'difftest/rvv_mem.c', 'difftest/lane_run.py', 'proof/bridge/lanes/DiffLaneCheck.v'],
                isa_env='qemu-riscv64 7.2 and 11.1.3 VLEN 128/256/512; exhaustive 2^32 vfcvt run recorded but not re-run by check.py',
                compare='arithmetic NaN handled by the model (see rvv_vfmax cnan); vfcvt/vadd/vncvt exact',
                special=dict(nan=True, inf=True, signed_zero=True, denormal=True, int_boundary=True, note='27 SPECIAL + 5 NaN patterns, scales incl. denormal/huge'),
                per_function={'vfmul_vf': '63000', 'vfmax_vf': '63000', 'vfmin_vf': '63000', 'vfcvt_x_f': '700 (+ exhaustive 2^32 offline)', 'vadd_vx': '14000', 'vncvt16': '700', 'vncvt8_vse8': '65536',
                              'vle32/vse8/vsetvl list-level': 'DiffRvvMemData.v (lok_ cases)'},
                source='proof/bridge/lanes/difftest-lane-summary.json'),
}


def sha256_text(t):
    return hashlib.sha256(t.encode()).hexdigest()


def coq_files(pkg):
    root = B + PKGROOT[pkg]
    for r, ds, fs in os.walk(root):
        rel = r[len(root):] + '/'
        if any(s in rel for s in SKIP):
            continue
        for f in fs:
            if f.endswith(('.v', '.v.in')):
                yield os.path.join(r, f)


DEF = re.compile(r'^(?:Local\s+)?(?:Definition|Fixpoint|Inductive|Notation)\s+(\w+)\b', re.M)


def index_defs(pkg):
    idx = collections.defaultdict(list)
    for f in coq_files(pkg):
        try:
            t = open(f, errors='replace').read()
        except Exception:
            continue
        for m in DEF.finditer(t):
            line = t.count('\n', 0, m.start()) + 1
            # definition text: up to the first '.' followed by newline (rough)
            e = re.search(r'\.\s*\n', t[m.start():])
            body = t[m.start():m.start() + (e.end() if e else 600)]
            idx[m.group(1)].append(dict(file=f[len(B):], line=line, text=re.sub(r'\s+', ' ', body)[:700]))
    return idx



EXT = re.compile(r'\b(fp32_\w+|fp64_\w+|bits_of_fp32|fp32_of_\w+|Bplus|Bminus|Bmult|Bdiv|Bfma|Bcompare|Bopp|Bsqrt|binary_normalize|ZnearestE|Z\.\w+)\b')


def closure_of(idx, roots):
    seen, todo, ext = set(), list(roots), set()
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        for h in idx.get(n, [])[:1]:
            for m in re.finditer(r'\b([A-Za-z_]\w*)\b', h['text'][len('Definition'):]):
                t = m.group(1)
                if t in idx and t not in seen and t != n:
                    todo.append(t)
            for m in EXT.finditer(h['text']):
                ext.add(m.group(1))
    return sorted(seen - set(roots)), sorted(ext)


def named_functions(contract):
    # identifiers applied as functions in Require/Ensure that are not assertion predicates / structural
    ids = set()
    for m in re.finditer(r'(?<![\w:@>.])([A-Za-z_][\w]*)\s*\(', contract):
        n = m.group(1)
        if n in STRUCTURAL or n.startswith(('qcp_', '__riscv', 'Q6_')):
            continue
        ids.add(n)
    ids -= {'exists'}
    return sorted(ids)


def predicates(contract):
    return sorted(set(re.findall(r'\b(\w+::(?:full|undef_full|seg|undef_seg|missing_i|undef_missing_i))', contract)))


TYPEDEF = re.compile(r'typedef struct (v[a-z0-9_]+|HVX_\w+)\s*\{\s*([a-z ]+?)\s+s\[([^\]]+)\];')
TYPEDEF_DIRS = {'W04': 'shim', 'W06': 'contracts', 'W07': 'proof/units/rvv', 'W08': 'shim', 'W09': 'contracts',
                'W10': 'contracts', 'W14': 'contracts', 'W15': 'contracts/include-hvx', 'W17': 'lib/contracts',
                'W22': 'contracts'}


def typedefs():
    """register struct typedefs written in each package's contract/frontend files (field element type per register type)"""
    out = collections.OrderedDict()
    for pkg, d in TYPEDEF_DIRS.items():
        root = B + PKGROOT[pkg] + '/' + d
        for r, ds, fs in os.walk(root):
            rel = r[len(B + PKGROOT[pkg]):] + '/'
            if any(x in rel for x in SKIP):
                continue
            for f in sorted(fs):
                if not f.endswith(('.h', '.in')):
                    continue
                t = open(os.path.join(r, f), errors='replace').read()
                for m in TYPEDEF.finditer(t):
                    out.setdefault(pkg, []).append(dict(
                        type=m.group(1), field_type=m.group(2), lanes=m.group(3),
                        file=os.path.join(r, f)[len(B):], line=t.count('\n', 0, m.start()) + 1))
    return out


def main():
    raw = json.load(open(RAW))
    defidx = {p: index_defs(p) for p in PKGROOT}
    inv = collections.OrderedDict()
    for r in sorted(raw, key=lambda x: (x['isa'], x['name'], x['pkg'], x['file'], x['line'])):
        if r['name'] == 'qcp_assert':
            r['isa'] = 'common'
        k = '%s:%s' % (r['isa'], r['name'])
        e = inv.setdefault(k, dict(isa=r['isa'], function=r['name'], entries=[]))
        nf = named_functions(r['contract'])
        defs = {}
        for n in nf:
            hits = defidx[r['pkg']].get(n, [])
            defs[n] = [dict(file=h['file'], line=h['line']) for h in hits][:6]
        closure, ext = closure_of(defidx[r['pkg']], nf)
        e['entries'].append(dict(
            package=r['pkg'], contract_file=r['file'], contract_file_sha256=r['file_sha256'], line=r['line'],
            kind=r['kind'], signature=r['sig'], contract=r['contract'], predicates=predicates(r['contract']),
            named_coq_functions=nf, coq_definitions=defs, coq_closure=closure, external_refs=ext,
            contract_text_sha256=sha256_text(r['sig'] + ' ' + r['contract'])))
    # per-function summary: distinct contract texts after replacing placeholders @N@ @L@ @VLENB@ by @N@
    for k, e in inv.items():
        groups = collections.defaultdict(list)
        for x in e['entries']:
            t = re.sub(r'@(L|VLENB)@', '@N@', x['signature'] + ' ' + x['contract'])
            groups[sha256_text(t)].append(x['package'])
        e['distinct_texts'] = len(groups)
        e['packages'] = sorted({x['package'] for x in e['entries']})
        e['text_groups'] = [sorted(set(v)) for v in groups.values()]
    out = collections.OrderedDict()
    out['schema'] = 'w32-inventory-v1'
    out['scope'] = 'RVV (incl. vsetvl, qcp_p_copy_*) and HVX (incl. qcp_p_copy_HVX_Vector) contracts of the 16 approved packages (W04 W06 W07 W08 W09 W10 W14 W15 W17 W22 contain RVV/HVX contracts; W02 W12 W16 W21 W24 W27 contain none)'
    out['note'] = 'contract texts are whitespace-normalised; @N@/@L@/@VLENB@ are the per-package placeholders of VLMAX lanes. The per-function field distinct_texts counts texts after unifying the three placeholders.'
    out['difftest_by_package'] = DT
    out['register_typedefs_by_package'] = typedefs()
    out['functions'] = inv
    json.dump(out, open(OUT, 'w'), indent=1)
    n = len(inv)
    print('functions', n, 'entries', sum(len(e['entries']) for e in inv.values()),
          'multi-package', sum(1 for e in inv.values() if len(e['packages']) > 1),
          'differing', sum(1 for e in inv.values() if len(e['packages']) > 1 and e['distinct_texts'] > 1))


main()
