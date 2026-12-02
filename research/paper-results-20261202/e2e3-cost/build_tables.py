#!/usr/bin/env python3
"""Build e2-table.csv, e3-table.csv, shared-infra.csv from the ledger, approvals and supervisor rechecks.
Read-only on the source tree.  Missing -> NR, not applicable -> N/A, never 0."""
import json,os,csv,glob,datetime,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from loc_count import count
B='/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106'
R=B+'/rechecks'
led={w['worker']:w for w in json.load(open(B+'/LEDGER.json'))}
def wk(prefix): return next(v for k,v in led.items() if k.startswith(prefix))
def appr(path):
    try:return json.load(open(f'{B}/{path}'))
    except Exception:return {}
def ptime(s):
    for f in('%Y-%m-%dT%H:%M:%S','%Y-%m-%d %H:%M:%S'):
        try:return datetime.datetime.strptime(s[:19],f)
        except Exception:pass
def gate(d):
    """returns (seconds|None, method, passed, rc, n_gates)"""
    for rel in('status.json','run/status.json','run/r1/status.json'):
        p=f'{R}/{d}/{rel}'
        if os.path.exists(p):break
    else:return (None,'NR (no status.json)',None,None,None)
    try:s=json.load(open(p))
    except Exception:return (None,'NR (unreadable)',None,None,None)
    passed=s.get('passed',s.get('verdict')); rc=s.get('rc')
    ng=s.get('n_gates')
    if s.get('seconds') is not None: return (s['seconds'],'status.seconds',passed,rc,ng)
    a,b=ptime(str(s.get('started',''))) if s.get('started') else None,ptime(str(s.get('finished',''))) if isinstance(s.get('finished'),str) else None
    if a and b: return ((b-a).total_seconds(),'finished-started',passed,rc,ng)
    recs=s.get('records'); 
    if isinstance(recs,list):
        t=sum(r.get('seconds',0) for r in recs if isinstance(r,dict))
        return (round(t,1),'sum of per-step seconds in status records (aggregate over steps that ran in parallel under --jobs 32: neither wall nor CPU time)',passed,rc,ng)
    st=s.get('stages')
    if isinstance(st,dict):
        t=0;ok=False
        for v in st.values():
            if isinstance(v,dict) and v.get('seconds') is not None:t+=v['seconds'];ok=True
        if ok:return (round(t,1),'sum of stage seconds',passed,rc,ng)
    return (None,'NR (status.json has no timing)',passed,rc,ng)
def cost(wname):
    w=led[wname]
    part='partial(lower bound)' if w['tokens_partial'] else 'complete'
    return dict(worker=wname,runs=w['run_count'],failed_runs=w['failed_or_error_runs'],agent_wall_h=round(w['total_wall_s']/3600,2),
      in_tok=w['total_input_tokens'],out_tok=w['total_output_tokens'],cache_read_tok=w['total_cache_read_tokens'],cache_write_tok=w['total_cache_write_tokens'],
      est_usd=w['total_cost_usd'] if w['total_cost_usd'] is not None else 'NR',token_record=part)
def nr(x): return 'NR' if x is None else x
def split(g):
    """-> (wall_s, step_sum_s). wall only if the run recorded it (status.seconds or started/finished)."""
    if g[0] is None: return ('NR','NR')
    if g[1] in('status.seconds','finished-started'): return (g[0],'NR')
    return ('NR',g[0])
WALL_NOTE={'w13x/run':'approval text: full run ~4.5 h','w19x/run':'approval text: full run 4-6 h','w25v2/run':'approval text: ~3.6 h (status.seconds 9946 = 2.8 h)','w10-final':'check.log RESULT PASS, rc=0; no total time recorded (x86 QCP wall 1561 s)','w08-final':'check.log rc=0; no total time recorded'}
def pk(d):
    p=f'{R}/{d}/pkg' if os.path.isdir(f'{R}/{d}/pkg') else f'{R}/{d}'
    return p
# ---------- E2 ----------
# (op, source kernel/ISA, target, worker prefix, approval file, recheck dir, pkg dir, new-intrinsic note)
E2=[
('x8-lut','AVX2 u128','RVV u8v','w06','w06-e2-x8lut/APPROVAL.json','w06x','w06x','shared package with HVX row'),
('x8-lut','AVX2 u128','HVX vlut32 u128','w06','w06-e2-x8lut/APPROVAL.json','w06x','w06x','shared package with RVV row'),
('qs8-vprelu','AVX2 u16','RVV','w07','w07-e2-qs8vprelu/APPROVAL.json','w07v3','w07v3',''),
('qs8-vprelu','AVX2 u16','HVX','w07',None,None,None,'not done (needs fp32 IEEE ops; QEMU lacks HVX qf32/sf)'),
('f32-ibilinear','SSE u8','RVV u4v','w08','w08-e2-f32ibilinear/APPROVAL.json','w08-final','w08-final',''),
('f32-ibilinear','SSE u8','HVX','w08',None,None,None,'not done (worker report: run-time/load; qf32 not executable)'),
('f32-velu','AVX2 rr1_lut4_p4_perm u32','RVV','w09','w09-e2-f32velu/APPROVAL.json','w09-run','w09-pkg',''),
('f32-velu','AVX2 rr1_lut4_p4_perm u32','HVX','w09',None,None,None,'NR (no HVX record found)'),
('f32-vsigmoid','AVX rr2_p5_div u16','RVV u2v','w10','w10-e2-f32vsigmoid/APPROVAL.json','w10-final','w10-final',''),
('f32-vsigmoid','AVX rr2_p5_div u16','HVX','w10',None,None,None,'NR (no HVX record found)'),
('x32-unpool','SSE2','RVV m8','w33','w33-e2-x32unpool/APPROVAL-rvv.json','e2-w33r-v170','e2-w33r-v170',''),
('x32-unpool','SSE2','HVX','w33','w33-e2-x32unpool/APPROVAL-hvx.json','e2-w33h-v170','e2-w33h-v170',''),
('xx-pad','SSE2','RVV','w34','w34-e2-xxpad/APPROVAL-rvv.json','e2-w34r-v170','e2-w34r-v170',''),
('xx-pad','SSE2','HVX','w34','w34-e2-xxpad/APPROVAL-hvx.json','e2-w34h-v170','e2-w34h-v170',''),
('s8-maxpool-9p','SSE4.1 u16','RVV u2v (e8m2)','w35','w35-e2-maxpool/APPROVAL-s8-rvv.json','w35s8','w35s8',''),
('s8-maxpool-9p','SSE4.1 u16','HVX','w35','w35-e2-maxpool/APPROVAL-s8-hvx.json','w35s8hvx','w35s8hvx',''),
('u8-maxpool-9p','SSE2 u16','RVV u2v (e8m2)','w35','w35-e2-maxpool/APPROVAL-u8-rvv.json','w35u8','w35u8',''),
('u8-maxpool-9p','SSE2 u16','HVX','w35','w35-e2-maxpool/APPROVAL-u8-hvx.json','w35u8hvx','w35u8hvx',''),
('x8-transposec 16x16','SSE2','RVV','w36','w36-e2-transposec/APPROVAL-x8-rvv.json','w36x8','w36x8',''),
('x16-transposec 8x8','SSE2','RVV','w36','w36-e2-transposec/APPROVAL-x16-rvv.json','e2-w36x16-v172','e2-w36x16-v172',''),
('x24-transposec 4x4','SSSE3','RVV','w36','w36-e2-transposec/APPROVAL-x24-rvv.json','w36x24','w36x24',''),
('x64-transposec 4x4','AVX','RVV','w36','w36-e2-transposec/APPROVAL-x64-rvv.json','w36x64','w36x64',''),
('x64-transposec 4x4','AVX','HVX','w36',None,None,None,'in progress, NOT approved (QCP symbolic execution done; 484/529 non-entail VCs Qed in last record)'),
('x8-packw x8c8 gemm-goi','AVX2','RVV','w37','w37-e2-x8packw/APPROVAL-rvv.json','e2-w37r-v172','e2-w37r-v172',''),
('x8-packw x8c8 gemm-goi','AVX2','HVX','w37','w37-e2-x8packw/APPROVAL-hvx.json','e2-w37h-v172','e2-w37h-v172',''),
('f32-vmulcaddc-minmax c4','SSE 2x','RVV (LMUL=1, vl<=4)','w38','w38-e2-vmulcaddc/APPROVAL.json','e2-w38-v170','e2-w38-v170',''),
('qu8-vprelu','AVX2','RVV','w39','w39-e2-qu8vprelu/APPROVAL-vprelu.json','e2-w39a-v170','e2-w39a-v170',''),
('qu8-vpreluc','AVX2','RVV','w39','w39-e2-qu8vprelu/APPROVAL-vpreluc.json','e2-w39b-v170','e2-w39b-v170',''),
('qu8-vrpreluc','AVX2','RVV','w39','w39-e2-qu8vprelu/APPROVAL-vrpreluc.json','e2-w39c-v170','e2-w39c-v170',''),
]
# requested intrinsic rows per worker (REQUEST-INTRINSIC.md), counted below
def req_rows(wdir):
    p=f'{B}/{wdir}/work/REQUEST-INTRINSIC.md'
    if not os.path.exists(p):return None
    n=0
    for l in open(p,errors='replace'):
        import re as _re
        if _re.match(r'^##\s+R\d',l): n+=1; continue
        if l.startswith('|') and not l.startswith('|---') and not l.startswith('| #') and not l.startswith('| 缺的') and not l.startswith('| intrinsic') and not l.startswith('| 名字') and not l.startswith('| 库') and l.strip('| \n'):
            n+=1
    return n
nrows={}
for r in E2: nrows[r[3]]=nrows.get(r[3],0)+1
rows=[]
for op,src,tgt,w,ap,rc,pkd,note in E2:
    wn=next(k for k in led if k.startswith(w))
    c=cost(wn)
    a=appr(ap) if ap else {}
    status=a.get('status','')
    if ap and status:
        outcome=status
        extra=a.get('conditions') or a.get('premises_added_2026-11-22')
        if a.get('premises_added_2026-11-22'):outcome+=' | premise added 11-22: ILP32/LP64 for HVX'
    else:
        outcome=note
    g=gate(rc) if rc else (None,'N/A (not attempted/not approved)',None,None,None)
    loc=count(pk(pkd)) if pkd else None
    if rc and g[0] is None and g[1].startswith('NR'): pass
    rr=req_rows(wn)
    rows.append({
     'operation':op,'source_isa_kernel':src,'target_isa_kernel':tgt,'worker':wn,
     'approval_file':ap or 'N/A',
     'new_intrinsics_requested_rows':('NR' if rr is None else rr) if ap else 'N/A',
     'new_intrinsics_rule':'rows of the worker REQUEST-INTRINSIC.md tables (worker-level, shared by all rows of the worker; includes x86/RVV/HVX variants and flags, not distinct final contracts); NR if worker has no such file (w06-w10 predate it)',
     'reused_proof_assets':('unified intrinsic library %s; rule tool %s'%(
        (a.get('library') or 'NR (not in approval record)'),(a.get('tool') or 'NR (not in approval record)'))) if ap else 'N/A',
     'proof_hand_coq_loc':loc['hand'] if loc else 'N/A',
     'proof_unit_manual_loc':loc['unit_manual'] if loc else 'N/A',
     'proof_qcp_generated_loc_excluded':loc['generated'] if loc else 'N/A',
     'loc_rule':'non-blank lines of .v under recheck pkg copy; excl vendored lib/tools/shim/dev; hand = not QCP-emitted; see README',
     'gate_wall_seconds':split(g)[0] if rc else 'N/A',
     'gate_step_seconds_sum':split(g)[1] if rc else 'N/A',
     'gate_time_note':(WALL_NOTE.get(rc,'') if rc else ''),
     'gate_seconds_method':g[1],
     'gate_rc':nr(g[3]) if rc else 'N/A','gate_n':nr(g[4]) if rc else 'N/A',
     'gate_dir':f'rechecks/{rc}' if rc else 'N/A',
     'peak_rss_gib':'NR','peak_rss_note':'check.py status does not record RSS; per-process cap 32-64 GiB (prlimit); only isolated figures in worker reports (e.g. w10 unit_goal.v 5.49 GB)',
     'worker_rows_sharing_cost':nrows[w],
     'agent_runs':c['runs'],'agent_failed_runs':c['failed_runs'],'agent_wall_h':c['agent_wall_h'],
     'in_tok':c['in_tok'],'out_tok':c['out_tok'],'cache_read_tok':c['cache_read_tok'],'cache_write_tok':c['cache_write_tok'],
     'est_usd_api_price':c['est_usd'],'token_record':c['token_record'],
     'cost_attribution':'WORKER TOTAL (all rows of the same worker share it; do not sum rows)',
     'outcome':outcome})
cols=list(rows[0])
with open('e2-table.csv','w',newline='') as f:
    wr=csv.DictWriter(f,cols);wr.writeheader();wr.writerows(rows)
print('e2 rows',len(rows))
# ---------- E3 ----------
E3=[
# pair, worker, approval, gate dir, class, feasible_original, native, conditions, outcome-override
('f32-vlrelu NEON u8 vs AVX u16 (E3-22)','w02','w02-avx-probe/APPROVAL.json','w02-v3-run','none (equivalent)','yes, under C-015/C-018','N/A (no difference)','C-015 readable batch/4+3 floats (XNN_OOB_READS); C-018 no in-place alias'),
('s8-rmax NEON vs RVV (E3-33)','w04','w04-e3-s8rmax/APPROVAL.json','w04-v3-run','RVV tail policy / ta-all-ones (XNN-003)','no: original B != A; B_fixed (V-006, _tu variant) == A','yes: QEMU rvv_ta_all_1s counterexample (ledger: kept as main result)','B_fixed variant patch; 0<n<=2^63-1'),
('s8-rmin NEON vs RVV (E3-33 family)','w17','w17-e3-rminmax-family/APPROVAL.json','w17-run/s8-rmin','RVV tail policy (XNN-003 family)','no: original RVV != A; _tu variant == A','yes: QEMU rvv_ta_all_1s counterexamples','_tu variant'),
('s8-rminmax NEON vs RVV','w17','w17-e3-rminmax-family/APPROVAL.json','w17-run/s8-rminmax','RVV tail policy (XNN-003 family)','no; _tu variant == A','yes: QEMU','_tu variant'),
('u8-rmin NEON vs RVV','w17','w17-e3-rminmax-family/APPROVAL.json','w17-run/u8-rmin','RVV tail policy (XNN-003 family)','no; _tu variant == A','yes: QEMU','_tu variant'),
('u8-rmax NEON vs RVV','w17','w17-e3-rminmax-family/APPROVAL.json','w17-run/u8-rmax','RVV tail policy (XNN-003 family)','no; _tu variant == A','yes: QEMU','_tu variant'),
('u8-rminmax NEON vs RVV','w17','w17-e3-rminmax-family/APPROVAL.json','w17-run/u8-rminmax','RVV tail policy (XNN-003 family)','no; _tu variant == A','yes: QEMU','_tu variant'),
('s8-vclamp NEON u64 vs AVX2 u128 (E3-34)','w12','w12-e3-vclamp/APPROVAL.json','w12-v3-run','layout/param (lo > hi, XNN-001)','yes under C-019 (lo<=hi); original A != B for lo>hi','yes: differential (stage 1, W20/W12; position-dependent difference at lo>hi)','C-019 lo<=hi + init assert; Hsz sizeof(__m256i)=32 (user-approved)'),
('u8-vclamp NEON u64 vs AVX2 u128 (E3-34)','w12','w12-e3-vclamp/APPROVAL.json','w12-v3-run','layout/param (lo > hi, XNN-001)','yes under C-019; original A != B for lo>hi','yes: differential','C-019; Hsz'),
('f32-vtanh NEON vs FMA3 rational_9_8 u16 (E3-01)','w13','w13-e3-vtanh/APPROVAL.json','w13x/run','overflow/UB (NEON tail reads up to 3 floats OOB)','yes under C-023 (batch/4+3 readable floats), C-018; original has OOB read UB','yes: PROT_NONE-page test, qemu-aarch64 SIGSEGV for n%4 in {1,2,3}','C-018, C-023'),
('f32-rmax NEON u16-acc4 vs RVV u8v (E3-09)','w14','w14-e3-f32rmax/APPROVAL.json','w14-v3-run','NaN (max semantics)','yes under C-017 (no NaN in Init/X); original A != B on NaN','yes at C level (v3 gate original_inequivalence_c_level; Init=NaN, X=x: A=NaN, B=x)','C-017'),
('f32-rmax NEON u16-acc4 vs AVX u32-acc4 (E3-10)','w21','w21-e3-f32rmax-avx/APPROVAL.json','w21v3/run','NaN (max semantics)','yes under C-017; original A != B on NaN','yes: QEMU NEON vs host AVX, 1924 cases (nan_init 127/127 differ)','C-017, C-018'),
('f32-vcopysign NEON u8 vs AVX u16 vs HVX u128 (E3-36)','w15','w15-e3-vcopysign/APPROVAL.json','w15b-run','none (bit-exact)','yes, original kernels','N/A (no difference)','C-016, C-018; HVX wrappers are bodyless contracts validated by qemu-hexagon difftest'),
('qs8-f32-vcvt NEON u32 vs AVX2 u16 (E3-25)','w16','w16-e3-qs8f32cvt/APPROVAL.json','w16v3/run','layout/param (zero_point range)','yes under C-007 (zp in int8) + batch+7 readable bytes; original A != B for zp outside [-32640,32640]','yes at C level (gate original_inequivalence_c_level, zp=32641,x=-128)','C-007, readable-slack, batch<=2^61-1'),
('f32-vexp NEON vs FMA3 rational_3_2_div (E3-03)','w19','w19-e3-vexp/APPROVAL.json','w19x/run','NaN (clamp operand order, XNN-005)','no: original NOT equivalent on NaN inputs; A == B_fixed (V-008) under C-018, C-025','yes: 2^32 exhaustive (A qemu-aarch64, B host), + 7 NaN probes','B_fixed patch (swap clamp operands)'),
('f32-qs8-vcvt NEON u32 vs RVV u2v (E3-23)','w22','w22-e3-f32qs8cvt/APPROVAL.json','w22v3/run','NaN + layout/param (zp range)','no: CEX-1 NaN (XNN-005 family), CEX-2 zp=32641 (blocked by XNNPACK check); equivalent under conditions','yes: both counterexamples on real kernels','C-1 zp in [-128,127], C-017, C-018'),
('f32-vsqrt NEON sqrt u4/u8/u16 vs AVX sqrt u8/u16/u32 (E3-18)','w24','w24-e3-vsqrt/APPROVAL.json','w24-final/run/r1','overflow/UB (OOB tail read) ; AVX rsqrt = approximation contrast','yes under C1 (batch/4+3 readable floats); without C1 NEON reads OOB','differential 2^32 inputs (A == B1)','C1, C-018 (6 kernels, 9 pairs)'),
('qs8-vadd-minmax NEON ld64 u32 vs AVX2 mul32 u16 (E3-26)','w25','w25-e3-qs8vadd/APPROVAL.json','w25v2/run','overflow/domain (outside init image)','yes under C-027/C-028 (init image), C-018; original A != B outside the image','yes: cex reproduced at C/QEMU level (gate G13)','C-018, C-027, C-028'),
('x32-transposec NEON tbl128 vs SSE (E3-35)','w26','w26-e3-transposec/APPROVAL.json','w26x/run','none in domain','yes under C-022/C-024/C-026 (+2 user-signed bh=bh patches, R47 uninitialised-read assumption)','N/A (no counterexample inside domain)','C-018, C-022, C-024, C-026'),
('f32-vcmul NEON u8 vs FMA3 u16 (E3-38)','w27','w27-e3-vcmul/APPROVAL.json','w27-run','FP order/rounding (FMA fusion) + overflow NaN vs -Inf','no: REFUTED for n>=16; equivalent for 0<=n<16 (L1 legitimate numerical-strategy difference)','yes: n=1 witness measured (NEON bea7b5d7 vs FMA3 bea7b5d8); needs -ffp-contract=off premise (gcc/clang defaults differ)','C-018, C-021; compile premise -ffp-contract=off'),
# incomplete/other
('f32-vhswish NEON vs RVV u4v (E3-37)','w28',None,None,'FP rounding (27.0% of 2^32 inputs differ, within XNNPACK tolerance)','NR (no proof package)','differential only: 1,160,927,381 / 2^32 single-lane inputs differ','stage 1 only; proof package unfinished'),
('f32-vclamp (E3, worker w29)','w29',None,None,'NR','NR','NR','worker produced no REPORT (ledger: 0 successful runs recorded)'),
('s8/u8-vclamp duplicate (E3-34, worker w20)','w20','w20-e3-s8vclamp/APPROVAL.json',None,'layout/param (lo > hi)','N/A (stopped: duplicate of w12)','stage-1 results reused by w12','stopped by supervisor 11-09'),
('s8-rmax NEON vs HVX (probe)','w03','w03-hvx-probe/APPROVAL.json',None,'N/A (HVX meets rmax spec; probe, not a pair)','N/A','N/A','PROBE ONLY, not final'),
('XNN-005 NaN clamp family survey (w23)','w23',None,None,'NaN (clamp operand order) across gemm/igemm/dwconv/vmulcaddc/rmax/velu siblings','N/A (analysis only, no QCP proof)','yes: reproduced on gcc/clang x86, aarch64 QEMU, wasm','not supervisor reviewed'),
]
rows=[]
shared3={}
for p,w,ap,gd,cls,feas,nat,cond in E3: shared3[w]=shared3.get(w,0)+1
for p,w,ap,gd,cls,feas,nat,cond in E3:
    wn=next(k for k in led if k.startswith(w)); c=cost(wn)
    a=appr(ap) if ap else {}
    g=gate(gd) if gd else (None,'N/A',None,None,None)
    rows.append({'implementation_pair':p,'worker':wn,'difference_class':cls,'feasible_in_original_setting':feas,
      'native_qemu_reproduction':nat,'conditions_or_patch':cond,
      'outcome':a.get('status') or 'no approval record (ledger: %s)'%(led[wn]['approval'] or 'unreviewed'),
      'gate_wall_seconds':split(g)[0] if gd else 'N/A','gate_step_seconds_sum':split(g)[1] if gd else 'N/A','gate_time_note':(WALL_NOTE.get(gd,'') if gd else ''),'gate_seconds_method':g[1],'gate_dir':f'rechecks/{gd}' if gd else 'N/A',
      'worker_pairs_sharing_cost':shared3[w],'agent_runs':c['runs'],'agent_failed_runs':c['failed_runs'],'agent_wall_h':c['agent_wall_h'],
      'in_tok':c['in_tok'],'out_tok':c['out_tok'],'cache_read_tok':c['cache_read_tok'],'cache_write_tok':c['cache_write_tok'],
      'est_usd_api_price':c['est_usd'],'token_record':c['token_record'],'cost_attribution':'WORKER TOTAL (shared by pairs of same worker; do not sum rows)',
      'peak_rss_gib':'NR','upstream_status':'NR (not recorded in worker ledger)'})
with open('e3-table.csv','w',newline='') as f:
    wr=csv.DictWriter(f,list(rows[0]));wr.writeheader();wr.writerows(rows)
print('e3 rows',len(rows))
# ---------- shared infra ----------
INF=[('w30-intr-x86','unified x86 intrinsic library','w30-intr-x86/APPROVAL.json'),('w31-intr-neon','unified NEON intrinsic library','w31-intr-neon/APPROVAL.json'),
('w32-intr-rvv-hvx','unified RVV(VLEN 128/256/512)+HVX intrinsic library','w32-intr-rvv-hvx/APPROVAL.json'),('w40-e2-lib','E2 library maintainer (v1.7.x additions)',None),
('w05-tool-v15','rule tool rvv_ptr_lower v1.x (to v1.13 approved after rechecks)','w05-tool-v15/APPROVAL.json'),('w41-e2-tool','E2 rule tool maintainer (v1.22 diff)',None),
('w18-qcp-byvalue-audit','QCP by-value struct (B1) audit',None),('w01-v2-template','v2 package template (f32-vadd) ',  'w01-v2-template/APPROVAL.json'),
('w11-bug-siblings','XNN-003 family bug sibling scan','w11-bug-siblings/APPROVAL.json'),('w00-smoke','smoke test',None),('w02-avx-probe','AVX probe (also yielded E3-22 pair; counted in E3 table)',None),('w03-hvx-probe','HVX probe (not final)',None)]
rows=[]
for wn,desc,ap in INF:
    c=cost(wn);a=appr(ap) if ap else {}
    rows.append({'worker':wn,'role':desc,'approval':a.get('status') or led[wn]['approval'] or 'unreviewed','agent_runs':c['runs'],'failed_runs':c['failed_runs'],
      'agent_wall_h':c['agent_wall_h'],'in_tok':c['in_tok'],'out_tok':c['out_tok'],'cache_read_tok':c['cache_read_tok'],'cache_write_tok':c['cache_write_tok'],
      'est_usd_api_price':c['est_usd'],'token_record':c['token_record'],'size':'see below','cost_class':'shared infrastructure (not per kernel)'})
sizes={}
j=json.load(open('intrinsics-counts.json'))
last=list(j)[-1]
sizes['w30-intr-x86']=f"x86 contracts at {last}: {j[last]['x86']['declared']} (v1: {j['intrinsics-v1']['x86']['declared']})"
sizes['w31-intr-neon']=f"NEON contracts at {last}: {j[last]['neon']['declared']} (v1: {j['intrinsics-v1']['neon']['declared']})"
sizes['w32-intr-rvv-hvx']=f"RVV {j[last]['rvv']['declared']} (per VLEN, x3 headers) + HVX {j[last]['hvx']['declared']} at {last} (v1: RVV {j['intrinsics-v1']['rvv']['declared']}, HVX {j['intrinsics-v1']['hvx']['declared']})"
sizes['w40-e2-lib']='library v1.7.0-v1.7.3 additions (E2 requests); counts in intrinsics-library.md'
sizes['w05-tool-v15']='rule tool; rules R1-R53+ (see tools/rvv_ptr_lower README); LOC: see tool_loc below'
for r in rows:
    r['size']=sizes.get(r['worker'],'NR')
# tool LOC
tdir='/srv/home/yuechunsun/tools/lean/tools/rvv_ptr_lower'
def loc(p):return sum(1 for l in open(p,errors='replace') if l.strip())
try:
    tl={f:loc(f'{tdir}/{f}') for f in os.listdir(tdir) if f.endswith('.py') and os.path.isfile(f'{tdir}/{f}')}
    tool=f"CURRENT repo tools/rvv_ptr_lower non-blank .py LOC total {sum(tl.values())} (rvv_ptr_lower.py {tl.get('rvv_ptr_lower.py','NR')}, rule_tests*.py {sum(v for k,v in tl.items() if k.startswith('rule_tests'))})"
    for r in rows:
        if r['worker'] in('w05-tool-v15','w41-e2-tool'):r['size']=tool
except Exception as e: pass
# subtotal rows
core=['w30-intr-x86','w31-intr-neon','w32-intr-rvv-hvx','w40-e2-lib','w05-tool-v15','w41-e2-tool','w18-qcp-byvalue-audit']
tot=lambda k:sum(r[k] for r in rows if r['worker'] in core)
rows.append({'worker':'SUBTOTAL (core shared: library w30,w31,w32,w40; tool w05,w41; audit w18)','role':'sum of worker totals; wall hours are concurrent-agent sums, NOT elapsed time and NOT CPU time',
 'approval':'','agent_runs':tot('agent_runs'),'failed_runs':tot('failed_runs'),'agent_wall_h':round(tot('agent_wall_h'),2),
 'in_tok':tot('in_tok'),'out_tok':tot('out_tok'),'cache_read_tok':tot('cache_read_tok'),'cache_write_tok':tot('cache_write_tok'),
 'est_usd_api_price':round(sum(r['est_usd_api_price'] for r in rows if r['worker'] in core and r['est_usd_api_price']!='NR'),1),
 'token_record':'mixed; * runs are lower bounds','size':'','cost_class':'subtotal'})
with open('shared-infra.csv','w',newline='') as f:
    wr=csv.DictWriter(f,list(rows[0]));wr.writeheader();wr.writerows(rows)
print('infra rows',len(rows))
