#!/usr/bin/env python3
"""Compile E1 cost / size / verdict table (read-only on records). Writes e1-cost.csv, e1-cost-shared.csv, e1-cost-raw.json.
Run:  python3 extract_e1_cost.py   (after proof_size.py has produced proof_size_raw.json)
Inputs: build/e1-codex-20261111 (workers), build/newserver-check-20261129 + build/e2e3-workers-20261106/rechecks (supervisor rechecks).
Nothing is executed except reading JSON/text files; no auth material is read (only ~/.codex session service_tier fields, as cost_guard.py does)."""
import os,re,json,glob,csv,difflib,datetime,statistics,collections
ROOT='/srv/home/yuechunsun/tools/lean/build'
E1=ROOT+'/e1-codex-20261111'
OUT=os.path.dirname(os.path.abspath(__file__))
NS=ROOT+'/newserver-check-20261129'; OLD=ROOT+'/e2e3-workers-20261106/rechecks'
# ---- price model copied from cost_guard.py (USD per 1M tokens; STANDARD; flex tier = 0.5x) ----
SINCE='2026-11-12T03:00:00Z'
P={'in':2.0,'cached':0.10,'cwrite':2.50,'out':10.0}
# ---- kernel table: kernel, worker dir, approval file, recheck status dir, verdict class, side(s) of fix, variant glob(s) ----
K=[ # id, kernel, worker, approval, recheck dir, class, fix sides
('c01','qd8-f32-qc4w-gemm-minmax','c01-qd8-qc4w-gemm','APPROVAL.json',OLD+'/e1c01c/run','cond',''),
('c02','f32-dwconv-minmax','c02-dwconv-minmax','APPROVAL.json',OLD+'/e1c02/run','refuted',''),
('c03g','f32-gemm-minmax','c03-gemm-igemm','APPROVAL-GEMM.json',NS+'/gemm3/run','cond',''),
('c03i','f32-igemm-minmax','c03-gemm-igemm','APPROVAL-igemm.json',OLD+'/e1c03-igemm/run','cond',''),
('c04','f32-conv-hwc2chw','c04-conv-hwc2chw','APPROVAL.json',OLD+'/e1c04-38a-relocated','refuted',''),
('c05','f32-maxpool','c05-maxpool','APPROVAL.json',OLD+'/e1c05b/pkg/.runs/supervisor-01','fix','A'),
('c06','f32-dwconv2d-chw','c06-dwconv2d-chw',None,None,'refuted',''),
('c07','f32-argmaxpool','c07-argmaxpool','APPROVAL.json',OLD+'/e1c07/run','fix','A+Bopt'),
('c08','qs8-vadd-minmax','c08-qs8-vadd','APPROVAL.json',OLD+'/e1c08/run','fix','Bopt'),
('c09','qs8-rdsum','c09-qs8-rdsum','APPROVAL.json',OLD+'/e1c09-v167/run','equiv',''),
('c10','qu8-rdsum','c10-qu8-rdsum','APPROVAL.json',OLD+'/e1c10-v167/run','equiv',''),
('c11','x32-transposec','c11-x32-transposec','APPROVAL.json',OLD+'/e1c11-v166/run','equiv',''),
('c12','f32-f16-vcvt','c12-f32-f16-vcvt','APPROVAL.json',OLD+'/e1c12/run','cond',''),
('c13','qu8-vadd-minmax','c13-qu8-vadd','APPROVAL.json',OLD+'/e1c13/run','fix','Bopt'),
('c14','f32-vrndne','c14-f32-vrndne','APPROVAL.json',OLD+'/e1c14b/run','equiv',''),
('c15','qs8-vlrelu','c15-qs8-vlrelu','APPROVAL.json',OLD+'/e1c15/runs/supervisor-01','fix','Bopt'),
('c16','qs8-vcvt','c16-qs8-vcvt','APPROVAL.json',OLD+'/e1c16c/run','fix','Bopt'),
('c17','x32-packw','c17-x32-packw','APPROVAL.json',OLD+'/e1c17-v166/run','fix','Bopt'),
('c18','qs8-vmul-minmax-fp32','c18-qs8-vmul','APPROVAL.json',OLD+'/e1c18/run','refuted',''),
('c19','f32-vadd','c19-f32-vadd','APPROVAL.json',NS+'/c19/run','cond',''),
('c20','f32-vsub','c20-f32-vsub','APPROVAL.json',NS+'/c20/run','cond',''),
('c21','f32-vmul','c21-f32-vmul','APPROVAL.json',NS+'/c21/run','cond',''),
('c22','f32-vmulc','c22-f32-vmulc','APPROVAL.json',NS+'/c22/run','equiv',''),
('c23','f32-vdiv','c23-f32-vdiv','APPROVAL.json',NS+'/c23r/run','cond',''),
('c24','f32-vsqrt','c24-f32-vsqrt','APPROVAL.json',NS+'/c24/run','cond',''),
('c25','f32-vmax','c25-f32-vmax','APPROVAL.json',NS+'/c25/run','cond',''),
('c26','f32-vmin','c26-f32-vmin','APPROVAL.json',NS+'/c26/run','cond',''),
('c27','f32-vlrelu','c27-f32-vlrelu','APPROVAL.json',NS+'/c27/run','cond',''),
('c28','f32-vcmul','c28-f32-vcmul','APPROVAL.json',NS+'/c28/run','cond',''),
('c29','s8-vclamp','c29-s8-vclamp','APPROVAL.json',NS+'/c29/run','cond',''),
('c30','u8-vclamp','c30-u8-vclamp','APPROVAL.json',NS+'/c30r/run','fix','Bopt'),
('c31','qs8-rsum','c31-qs8-rsum','APPROVAL.json',NS+'/c31/run','equiv',''),
('c32','qu8-rsum','c32-qu8-rsum','APPROVAL.json',NS+'/c32/run','equiv',''),
('c33','qs8-f32-vcvt','c33-qs8-f32-vcvt','APPROVAL.json',NS+'/c33r/run','cond',''),
('c34','qu8-f32-vcvt','c34-qu8-f32-vcvt','APPROVAL.json',NS+'/c34r/run','cond',''),
]
CLASS={'equiv':'orig-equivalent','cond':'orig-NE + conditional-equiv (no code change)','fix':'orig-NE + equiv-after-fix','refuted':'refuted-only'}
NEWSERVER=set('c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c03g'.split())
def nr(x): return 'NR' if x is None else x

# ---------------- source sizes / fix LOC ----------------
def lines(p): return open(p,errors='replace').read().splitlines()
def code_lines(p):
    n=0;inb=False
    for l in lines(p):
        s=l.strip()
        if inb:
            if '*/' in s: inb=False
            continue
        if not s or s.startswith('//'): continue
        if s.startswith('/*'):
            if '*/' not in s: inb=True
            continue
        n+=1
    return n
def impl_dir(w,kid):
    for d in (E1+'/%s/work/pkg/impl',E1+'/%s/work/impl'):
        if os.path.isdir(d%w): return d%w
def find_impl(w,name,kid):
    d=impl_dir(w,kid)
    a=glob.glob(d+'/%s.A-neon.c'%name); b=glob.glob(d+'/%s.Bopt-rvv.c'%name)
    if not a: a=glob.glob(d+'/*.A-neon.c') if kid not in('c03g','c03i') else []
    if not b: b=glob.glob(d+'/*.Bopt-rvv.c') if kid not in('c03g','c03i') else []
    return (a[0] if a else None),(b[0] if b else None)
def diffstat(orig,fixed):
    a=lines(orig); b=lines(fixed); add=rem=0
    for l in difflib.unified_diff(a,b,lineterm='',n=0):
        if l.startswith(('+++','---','@@')): continue
        if l.startswith('+'): add+=1
        elif l.startswith('-'): rem+=1
    return add,rem
def patch_stat(p):
    add=rem=0
    for l in lines(p):
        if l.startswith(('+++','---','@@','diff ','index ')): continue
        if l.startswith('+'): add+=1
        elif l.startswith('-'): rem+=1
    return add,rem
def fix_loc(w,name,kid,sides):
    """returns dict side->(add,rem) from the fixed variant file in pkg/variants vs the frozen original in pkg/impl"""
    res={}; src=''
    vd=E1+'/%s/work/pkg/variants'%w
    a,b=find_impl(w,name,kid)
    for side,orig in (('A',a),('Bopt',b)):
        if side=='A' and 'A' not in sides.split('+'): continue
        if side=='Bopt' and 'Bopt' not in sides.split('+'): continue
        pat='*A_fixed*.c' if side=='A' else '*Bopt_fixed*.c'
        fs=sorted(glob.glob(vd+'/'+pat))
        if fs and orig: res[side]=diffstat(orig,fs[0]); src=os.path.basename(fs[0])
    return res
# c05: variant file includes the user-signed QCP-007 alpha rename; the approved fix is the size_t patch only (1 line)
C05_PATCH=E1+'/c05-maxpool/work/pkg/variants/A_fixed-size_t.patch'

# ---------------- verdict / conditions ----------------
def cond_ids(txt):
    ids=sorted(set(re.findall(r'C-\d{3}[a-z]?',txt)))
    ids+=sorted(set(re.findall(r'\[VEKTO-[A-Za-z]+-[A-Za-z-]+\]',txt)))
    return ids
EXTRA_COND={ # manual additions where the approval text names a condition without an id
 'c04':['Bopt_readable_prefix(12B, B contract only)','M-field-distinct(extended)'],
 'c07':['C-032'],'c15':['C-034'],'c16':['C-033'],'c17':['extra_bytes%4==0(unnumbered)'],
 'c29':['int32 param fields in [-128,127] (VEKTO-C-candidate)'],
 'c32':['public memory contract only'],
 'c18':['XNNPACK param domain: |A-B|<=1 tolerance relation proved (VEKTO-R-candidate)'],
 'c14':['observation: numerically equal or both NaN (NaN payload bits not compared)'],
 'c22':['observation: bit-identical or both NaN'],
 'c33':['observation: numeric equal or both NaN'],'c34':['observation: numeric equal or both NaN'],
 'c03g':['observation: numeric/NaN-class'],
 'c09':['C-005'],'c10':['C-005'],'c31':['C-004'],
}
# ---------------- verifier status ----------------
def pick(j,keys):
    for k in keys:
        if k in j and isinstance(j[k],(int,float)) and not isinstance(j[k],bool): return k,j[k]
    return None,None
def parse_utc(s):
    s=s.replace('Z','+00:00'); return datetime.datetime.fromisoformat(s).timestamp()
def verifier(rdir,kid):
    r={'gate_wall_s':'NR','gate_wall_src':'','peak_rss_gib':'NR','rss_src':'','gate_rc':'NR','gate_passed':'NR','host':'','gen_max_s':'NR','gen_src':'','status_path':''}
    if not rdir: return r,{}
    f=rdir+'/status.json'
    if not os.path.exists(f): return r,{}
    j=json.load(open(f)); r['status_path']=f.replace(ROOT+'/','')
    r['gate_rc']=j.get('rc',j.get('exit_code','NR')); r['gate_passed']=j.get('passed','NR')
    r['host']='this-server(11-29..12-01)' if rdir.startswith(NS) else 'gpublaze (relocated recheck 11-12..11-19)'
    k,v=pick(j,['seconds','wall_seconds','elapsed'])
    if v is not None: r['gate_wall_s']=round(v,1); r['gate_wall_src']='status.'+k
    elif j.get('started_utc') and j.get('finished_utc'):
        try: r['gate_wall_s']=round(parse_utc(j['finished_utc'])-parse_utc(j['started_utc']),1); r['gate_wall_src']='finished_utc-started_utc'
        except Exception: pass
    if r['gate_wall_s']=='NR' and rdir.startswith(NS):
        # derive from filesystem: run-dir birth time -> status.json mtime (run dir created by check.py at start)
        try:
            bt=int(os.popen("stat -c %%W '%s'"%rdir).read().strip()); mt=os.path.getmtime(f)
            if bt>0 and mt>bt: r['gate_wall_s']=round(mt-bt,1); r['gate_wall_src']='derived: status.json mtime - run-dir birth time'
        except Exception: pass
    if r['gate_wall_s']=='NR' and j.get('started_utc') and rdir.startswith(OLD+'/e1c05b'):
        pass
    for kk in ('maxrss_kib','children_peak_rss_kib','children_maxrss_kib'):
        if kk in j: r['peak_rss_gib']=round(j[kk]/1048576,2); r['rss_src']=kk; break
    else:
        agg=j.get('resource_children_aggregate') or {}
        if 'maxrss_kib' in agg: r['peak_rss_gib']=round(agg['maxrss_kib']/1048576,2); r['rss_src']='resource_children_aggregate.maxrss_kib'
    # largest QCP generation command (label starts with 'generate' and is a qcp generation) -- only where commands carry labels+seconds
    cm=j.get('commands') if isinstance(j.get('commands'),list) else []
    g=[(c.get('seconds') or 0,c.get('label')) for c in cm if isinstance(c,dict) and str(c.get('label','')).startswith('generate') and c.get('seconds') is not None]
    if g and max(g)[0]>0.5: r['gen_max_s']=round(max(g)[0],1); r['gen_src']='status.commands label=%s'%max(g)[1]
    return r,j
def vc_summary(j,kid):
    parts=[]
    g=j.get('gates') if isinstance(j.get('gates'),dict) else {}
    def walk(d,p=''):
        for k,v in d.items():
            if isinstance(v,dict):
                if 'obligations' in v: parts.append('%s=%s'%((p+k).replace('_complete_body','').replace('complete_bodies_comparators_and_strategies.',''),v['obligations']))
                else: walk(v,p+k+'.')
    walk(g)
    if 'vc_total' in j: parts.append('kernel_vcs=%s;caller_vcs=%s'%(j['vc_total'],j.get('caller_vc_total')))
    if isinstance(j.get('units'),dict):
        for u,d in j['units'].items():
            if isinstance(d,dict) and 'vc_fields' in d: parts.append('%s=%s'%(u,d['vc_fields']))
    if 'actual_C_VC_fields' in j: parts.append('actual_C_VC_fields=%s'%j['actual_C_VC_fields'])
    if 'neon_fields' in j: parts.append('neon_fields=%s'%j['neon_fields'])
    if 'full_neon_main' in j and isinstance(j['full_neon_main'],dict): parts.append('neon_main_fields=%s'%j['full_neon_main'].get('fields'))
    if kid=='c03g': parts.append('private_kernel_fields=%s;public_and_comparator=%s'%(j.get('total_private_kernel_fields'),j.get('total_public_and_comparator_fields')))
    if kid=='c05':
        mb=j.get('main_bodies',{}).get('profiles',[])
        parts.append('main_body_VC_fields=%s'%[p.get('VC_fields') for p in mb])
    return '; '.join(parts) if parts else 'NR'
VC_MANUAL={ # numbers stated in APPROVAL.json text (not in status.json)
 'c16':'615 VCs (APPROVAL result)','c30':'538 VCs, B1 (APPROVAL result)','c02':None,'c07':None,
}
# ---------------- agent runs ----------------
TIER={}
def load_tiers():
    for g in glob.glob(os.path.expanduser('~/.codex/sessions/2026/*/*/*.jsonl')):
        tid=os.path.basename(g)[-42:-6]
        try:
            for l in open(g,errors='ignore'):
                m=re.search(r'"service_tier":"([a-z]+)"',l)
                if m and l[14:24]>='2026-11-12': TIER[tid]=m.group(1)
        except Exception: pass
def runs_of(w):
    out=[]
    for m in sorted(glob.glob(E1+'/%s/runs/run*/meta.json'%w)):
        meta=json.load(open(m)); d=os.path.dirname(m); ev=d+'/events.jsonl'
        r={'run':os.path.basename(d),'started':meta.get('started_utc'),'ended':meta.get('ended_utc'),'auth':meta.get('auth'),'exit':meta.get('exit_code'),'resume':bool(meta.get('resume')),'turns':0,'in':0,'cached':0,'cwrite':0,'out':0,'reasoning':0,'usd_std':0.0,'usd_est':0.0}
        tid=meta.get('resume')
        if os.path.exists(ev):
            head=open(ev,errors='replace').read(4000)
            if not tid:
                mm=re.search(r'"thread_id":"([^"]+)"',head); tid=mm.group(1) if mm else None
            for l in open(ev,errors='replace'):
                if '"turn.completed"' not in l: continue
                try: u=json.loads(l)['usage']
                except Exception: continue
                c=u.get('cached_input_tokens',0); w_=u.get('cache_write_input_tokens',0); i_all=u.get('input_tokens',0); o=u.get('output_tokens',0)
                r['turns']+=1; r['in']+=i_all; r['cached']+=c; r['cwrite']+=w_; r['out']+=o; r['reasoning']+=u.get('reasoning_output_tokens',0)
                un=max(0,i_all-c-w_)
                usd=(un*P['in']+c*P['cached']+w_*P['cwrite']+o*P['out'])/1e6
                r['usd_std']+=usd; r['usd_est']+=(0.5 if TIER.get(tid,'flex')=='flex' else 1.0)*usd
        else: r['no_events']=True
        # auth era
        if r['auth']=='sub': r['era']='sub'
        elif r['auth']=='api': r['era']='api'
        elif (r['started'] or '')>=SINCE: r['era']='api'   # cost_guard rule: started after switch and not sub => counted as API
        else: r['era']='pre-switch'
        out.append(r)
    return out
def agg_runs(rs):
    a={'n_runs':len(rs),'n_runs_with_usage':sum(1 for r in rs if r['turns']>0),'in':0,'cached':0,'out':0,'reasoning':0,'wall_s':0.0,'n_no_end':0,
       'api_runs':0,'sub_runs':0,'pre_runs':0,'usd_std':0.0,'usd_est':0.0,'first':None,'last':None}
    for r in rs:
        a['in']+=r['in']; a['cached']+=r['cached']; a['out']+=r['out']; a['reasoning']+=r['reasoning']
        if r['started'] and r['ended']:
            a['wall_s']+=parse_utc(r['ended'])-parse_utc(r['started'])
        else: a['n_no_end']+=1
        a[{'api':'api_runs','sub':'sub_runs','pre-switch':'pre_runs'}[r['era']]]+=1
        if r['era']=='api': a['usd_std']+=r['usd_std']; a['usd_est']+=r['usd_est']
        if r['started']: a['first']=min(a['first'] or r['started'],r['started'])
        if r['ended']: a['last']=max(a['last'] or r['ended'],r['ended'])
    return a
# ---------------- main ----------------
def main():
    load_tiers()
    psz=json.load(open(OUT+'/proof_size_raw.json')) if os.path.exists(OUT+'/proof_size_raw.json') else {}
    def proof_size(pkg):
        d=psz.get(pkg)
        if d is None: return None
        core=pervc=0; nv_core=nv_pervc=0; strat=0; gen=0
        for rel,r in d.items():
            if rel.split('/')[0]=='contracts':   # copies of the shared intrinsic library, not kernel-specific proof
                continue
            strat+=r['strat_lines']; gen+=r['gen_lines']
            batch=r['n_v']>30 or re.search(r'reuse|msg|batch|shard|transport|tactic|replay|canonical|fields|witness|vcs?($|/)',rel,re.I)
            if batch: pervc+=r['v_lines']; nv_pervc+=r['n_v']
            else: core+=r['v_lines']; nv_core+=r['n_v']
        return dict(core=core,nv_core=nv_core,pervc=pervc,nv_pervc=nv_pervc,strat=strat,gen=gen)
    runs_by_worker={}
    for w in sorted(set(k[2] for k in K)): runs_by_worker[w]=runs_of(w)
    rows=[]; raw={}
    for kid,name,w,appr,rdir,cls,sides in K:
        row=collections.OrderedDict()
        row['kernel']=name; row['worker_dir']=w
        ap={}
        if appr and os.path.exists(E1+'/%s/%s'%(w,appr)): ap=json.load(open(E1+'/%s/%s'%(w,appr)))
        txt=str(ap.get('status',''))+' '+str(ap.get('conditions',''))
        ids=cond_ids(txt)+EXTRA_COND.get(kid,[])
        row['verdict_class']=CLASS[cls]+(' [no APPROVAL file; stopped, handed to supervisor]' if kid=='c06' else '')
        row['approval_file']=appr or 'none'
        row['approved_date']=ap.get('time','NR')
        row['conditions']=';'.join(dict.fromkeys(ids)) if ids else ('N/A' if cls=='refuted' and kid!='c04' else 'none recorded')
        # fix LOC
        if cls=='fix':
            fl=fix_loc(w,name,kid,sides)
            if kid=='c05' and os.path.exists(C05_PATCH): fl={'A':patch_stat(C05_PATCH)}
            row['fix_side']=sides
            row['fix_loc_A_plus_minus']='%d/%d'%fl['A'] if 'A' in fl else '0/0'
            row['fix_loc_Bopt_plus_minus']='%d/%d'%fl['Bopt'] if 'Bopt' in fl else '0/0'
            if not fl: row['fix_loc_A_plus_minus']=row['fix_loc_Bopt_plus_minus']='NR'
        else:
            row['fix_side']='none'; row['fix_loc_A_plus_minus']='0/0'; row['fix_loc_Bopt_plus_minus']='0/0'
        # source sizes
        a,b=find_impl(w,name,kid)
        if kid=='c06':
            d=E1+'/c06-dwconv2d-chw/work/impl'; a=glob.glob(d+'/*A-neon.c')[0]; b=glob.glob(d+'/*Bopt-rvv.c')[0]
        row['A_lines']=len(lines(a)) if a else 'NR'; row['Bopt_lines']=len(lines(b)) if b else 'NR'
        row['A_code_lines']=code_lines(a) if a else 'NR'; row['Bopt_code_lines']=code_lines(b) if b else 'NR'
        pkg=E1+('/c03-gemm-igemm/work/pkg-gemm' if kid=='c03g' else '/%s/work/pkg'%w)
        ps=proof_size(pkg) if kid!='c06' else None
        if ps:
            row['proof_core_v_lines']=ps['core']; row['proof_core_v_files']=ps['nv_core']; row['proof_strategy_lines']=ps['strat']
            row['proof_pervc_v_lines']=ps['pervc']; row['proof_pervc_v_files']=ps['nv_pervc']
            row['proof_total_v_lines']=ps['core']+ps['pervc']
        else:
            for c in ('proof_total_v_lines','proof_core_v_lines','proof_core_v_files','proof_strategy_lines','proof_pervc_v_lines','proof_pervc_v_files'): row[c]='NR'
        # verifier
        vr,j=verifier(rdir,kid)
        row['n_vcs']=VC_MANUAL.get(kid) or (vc_summary(j,kid) if j else 'NR')
        row['gate_wall_s']=vr['gate_wall_s']; row['gate_wall_src']=vr['gate_wall_src']; row['gate_rc']=vr['gate_rc']
        row['peak_rss_gib_child_max']=vr['peak_rss_gib']; row['rss_src']=vr['rss_src']
        row['verifier_host']=vr['host']; row['qcp_gen_max_s']=vr['gen_max_s']; row['qcp_gen_src']=vr['gen_src']
        if kid=='c03g':
            g=[json.load(open(E1+'/c03-gemm-igemm/work/runs/msg46-supervisor%d-full01/generation/status.json'%v)) for v in (128,256,512)]
            row['qcp_gen_max_s']=round(max(x['seconds'] for x in g),1)
            row['qcp_gen_src']='c03 work/runs/msg46-supervisor{128,256,512}-full01/generation: '+'/'.join(str(round(x['seconds'])) for x in g)+' s'
            row['peak_rss_gib_qcp_gen']=round(max(x['peak_rss_kib'] for x in g)/1048576,1)
        if kid=='c03i':
            row['qcp_gen_src']='NR as single QCP time (status has native_generation_seconds 9534-9555 s for B per VLEN: elapsed of the original native generation records, kept as note)'
        row['status_path']=vr['status_path']
        # agent cost
        rs=runs_by_worker[w]
        if kid=='c03i':
            for c in ('n_runs','n_runs_with_usage','in_tokens','cached_tokens','uncached_in_tokens','out_tokens','reasoning_tokens','agent_wall_h','usd_api_est','usd_api_standard','auth_mix','first_start','last_end'): row[c]='see f32-gemm-minmax row (c03 worker shared)'
        else:
            a_=agg_runs(rs)
            row['n_runs']=a_['n_runs']; row['n_runs_with_usage']=a_['n_runs_with_usage']
            row['in_tokens']=a_['in']; row['cached_tokens']=a_['cached']; row['uncached_in_tokens']=a_['in']-a_['cached']; row['out_tokens']=a_['out']; row['reasoning_tokens']=a_['reasoning']
            row['agent_wall_h']=round(a_['wall_s']/3600,2)
            row['usd_api_est']=round(a_['usd_est'],2) if a_['api_runs'] else 'subscription/N-A'
            row['usd_api_standard']=round(a_['usd_std'],2) if a_['api_runs'] else 'subscription/N-A'
            row['auth_mix']='api=%d;sub=%d;pre-switch=%d'%(a_['api_runs'],a_['sub_runs'],a_['pre_runs'])
            row['first_start']=a_['first'] or 'NR'; row['last_end']=a_['last'] or 'NR'
            row['runs_without_end_or_usage']='no_end=%d;no_usage=%d'%(a_['n_no_end'],a_['n_runs']-a_['n_runs_with_usage'])
            raw[kid]=a_
        if kid=='c03i': row['runs_without_end_or_usage']='shared'
        row['redone_on_new_server']='yes' if kid in NEWSERVER else 'no (old server gpublaze)'
        rows.append(row)
    cols=list(rows[0].keys())
    for r in rows:
        for c in r:
            if c not in cols: cols.append(c)
    with open(OUT+'/e1-cost.csv','w',newline='') as f:
        wr=csv.DictWriter(f,fieldnames=cols,restval='NR'); wr.writeheader(); wr.writerows(rows)
    # shared construction workers
    sh=[]
    for d in sorted(os.listdir(E1)):
        if d.startswith(('clib','ctool')):
            a_=agg_runs(runs_of(d))
            sh.append(dict(worker_dir=d,n_runs=a_['n_runs'],in_tokens=a_['in'],cached_tokens=a_['cached'],out_tokens=a_['out'],agent_wall_h=round(a_['wall_s']/3600,2),usd_api_est=round(a_['usd_est'],2) if a_['api_runs'] else 'subscription/N-A',auth_mix='api=%d;sub=%d;pre-switch=%d'%(a_['api_runs'],a_['sub_runs'],a_['pre_runs'])))
    with open(OUT+'/e1-cost-shared.csv','w',newline='') as f:
        wr=csv.DictWriter(f,fieldnames=list(sh[0].keys())); wr.writeheader(); wr.writerows(sh)
    # summary by class (numeric columns only; NR / text cells skipped)
    def num(x):
        try: return float(x)
        except Exception: return None
    cols_s=['gate_wall_s','peak_rss_gib_child_max','A_lines','Bopt_lines','proof_total_v_lines','proof_core_v_lines','proof_strategy_lines','in_tokens','cached_tokens','out_tokens','agent_wall_h','n_runs','usd_api_standard']
    with open(OUT+'/e1-cost-summary.csv','w',newline='') as f:
        wr=csv.writer(f); wr.writerow(['verdict_class','column','n_with_value','n_rows','median','min','max','sum'])
        for cls_name in ['ALL']+list(CLASS.values()):
            sel=[r for r in rows if cls_name=='ALL' or r['verdict_class'].startswith(cls_name)]
            for c in cols_s:
                v=[num(r.get(c)) for r in sel]; v=[x for x in v if x is not None]
                if v: wr.writerow([cls_name,c,len(v),len(sel),round(statistics.median(v),2),round(min(v),2),round(max(v),2),round(sum(v),2)])
                else: wr.writerow([cls_name,c,0,len(sel),'NR','NR','NR','NR'])
    # per-run dump
    json.dump({w:runs for w,runs in runs_by_worker.items()},open(OUT+'/e1-cost-runs.json','w'),indent=0)
    # reconciliation with COST-NOW
    tot=sum(r['usd_est'] for rs in runs_by_worker.values() for r in rs if r['era']=='api')
    tot_s=sum(r['usd_std'] for rs in runs_by_worker.values() for r in rs if r['era']=='api')
    n=sum(1 for rs in runs_by_worker.values() for r in rs if r['era']=='api')
    # add shared workers
    for d in os.listdir(E1):
        if d.startswith(('clib','ctool')):
            for r in runs_of(d):
                if r['era']=='api': tot+=r['usd_est']; tot_s+=r['usd_std']; n+=1
    print('API-era runs (kernel+shared):',n,'usd_est=%.2f usd_std=%.2f'%(tot,tot_s),'; COST-NOW.json:',open(E1+'/COST-NOW.json').read().strip()[:120])
if __name__=='__main__': main()
