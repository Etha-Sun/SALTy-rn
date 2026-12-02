"""Compare actual QCP declaration surfaces with pinned canonical contracts.
Mutation checks exercise the same exact matcher. This is a partial audit,
not a replacement for either kernel's VC_Correct or whole-call closure.
"""
from pathlib import Path
import argparse,hashlib,json,re,sys,time
from bridge.kernel_contract import CONTRACT,ARGS,rvv_contract


def normalize(s):
    return re.sub(r'\s+','',re.sub(r'\brestrict\b','',s))


def declaration(text,name,raw=False,allow_body=False):
    matches=list(re.finditer(r'(?m)^\s*(?:static\s+)?(?:void|size_t)\s+'+re.escape(name)+r'\s*\(',text))
    # The shared RVV header and the standard assert prelude both declare
    # qcp_assert. Accept those repetitions only when EVERY declaration is exact.
    assert matches,(name,'missing declaration')
    result=[];snippets=[]
    for m in matches:
        start=m.start();pos=text.index('(',start);end=pos+1;depth=1
        while depth:
            depth+=(text[end]=='(')-(text[end]==')');end+=1
        ann=text.index('/*@',end)
        assert not text[end:ann].strip(),(name,'missing attached contract')
        stop=text.index('*/',ann)+2
        assert allow_body or text[stop:].lstrip().startswith(';'),(name,'expected bodyless declaration')
        result.append((normalize(text[start:end]),normalize(text[ann:stop])))
        snippets.append(text[start:stop]+';')
    if name=='qcp_assert':
        assert all(x==result[0]for x in result),(name,'different assert declarations')
        result=result[:1];snippets=snippets[:1]
    if raw=='all':return snippets
    return '\n'.join(snippets)if raw else tuple(result)


def mutations(want_text,have_text,name):
    expected=declaration(want_text,name);assert declaration(have_text,name)==expected
    count=0
    for side,original in [('canonical',want_text),('actual',have_text)]:
        chunks=declaration(original,name,raw='all')
        for index,chunk in enumerate(chunks):
            for pattern,replacement in [(r'\d','7'),(r'\*','&&'),(r'[A-Za-z_]','Z'),(r'Ensure','Require'),(r'With','Without'),(r'const','volatile')]:
                m=re.search(pattern,chunk)
                if not m:continue
                mutant_chunk=chunk[:m.start()]+replacement+chunk[m.end():]
                if mutant_chunk==chunk:continue
                mutant='\n'.join(chunks[:index]+[mutant_chunk]+chunks[index+1:])
                try:
                    pair=(declaration(mutant,name),declaration(have_text,name))if side=='canonical'else(expected,declaration(mutant,name))
                    rejected=pair[0]!=pair[1]
                except (AssertionError,ValueError,IndexError):rejected=True
                assert rejected,(name,side,index,'accepted single-edit mutant')
                count+=1
    assert count>0
    return count


def audit(pkg,rd,ledger,neon_run,rvv_run):
    pkg,rd=Path(pkg),Path(rd);assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
    s=dict(scope='canonical contracts and mutation detector only',partial=True,whole_kernel_verified=False,
        jobs=32,entrypoint_argv=[sys.executable,*sys.argv],contracts=[],mutations_rejected=0,audit_passed=False)
    lib=Path(ledger['library']['path'])
    try:
        assert hashlib.sha256((lib/'SHA256SUMS').read_bytes()).hexdigest()==ledger['library']['SHA256SUMS_sha256']
        for n,h in ledger['library']['files'].items():assert hashlib.sha256((lib/n).read_bytes()).hexdigest()==h,n
        for isa,vlen,pre in [('neon',128,neon_run)]+[('rvv',v,rvv_run)for v in [128,256,512]]:
            d=Path(pre)/(isa+str(vlen));actual=(d/'kernel.c').read_text();surface=(d/'kernel.in.c').read_text()
            hdr=lib/('neon/neon_contracts.h'if isa=='neon'else f'rvv/rvv_contracts_vlen{vlen}.h')
            canonical=hdr.read_text();assert surface.startswith(canonical)
            name='test_'+isa
            body_start=actual.index('void '+name+'(')
            # The full header is replayed through cpp; compare every bodyless
            # intrinsic/copy declaration in that canonical header, including unused ones.
            names=re.findall(r'(?m)^\s*(?:void|size_t)\s+((?:qcpo?_\w+|qcp_p_\w+|__riscv_\w+|qcp_copy_\w+))\s*\(',canonical)
            assert names
            names=list(dict.fromkeys(names))
            pairs=[(n,declaration(canonical,n),declaration(actual,n))for n in names]
            for n,want,have in pairs:
                assert have==want,(isa,vlen,n)
                s['mutations_rejected']+=mutations(declaration(canonical,n,raw=True),declaration(actual,n,raw=True),n)
                s['contracts'].append(dict(isa=isa,VLEN=vlen,function=n,
                    sha256=hashlib.sha256(json.dumps(want).encode()).hexdigest()))
            # Full public kernel contracts and the ordinary correction helper
            # use the same parser/mutation matcher as the library declarations.
            expected=CONTRACT if isa=='neon'else rvv_contract(vlen)
            expected_decl='void '+name+'('+ARGS+')\n'+expected+';'
            actual_decl=declaration(actual,name,raw=True,allow_body=True)
            assert declaration(actual_decl,name)==declaration(expected_decl,name)
            s['mutations_rejected']+=mutations(expected_decl,actual_decl,name)
            if isa=='rvv':assert 'mp_correct_nan' not in actual
        s['audit_passed']=True
        return s
    finally:(rd/'status.json').write_text(json.dumps(s,indent=2)+'\n')

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    for n in ['run-dir','neon-run','rvv-run']:a.add_argument('--'+n,type=Path,required=True)
    a.add_argument('--jobs',type=int,default=32);args=a.parse_args();assert args.jobs==32
    pkg=Path(__file__).resolve().parents[1]
    audit(pkg,args.run_dir.resolve(),__import__('paths').ledger(pkg),args.neon_run.resolve(),args.rvv_run.resolve())
    print('Canonical declarations and mutation detector passed; whole kernel incomplete -> rc=3.')
    raise SystemExit(3)
