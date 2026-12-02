"""Annotation-only joins with exact live RVV histories; no new intrinsic contracts."""
import re,hashlib,json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from rvv_functional import erase_comments,closing,tokens
ENTRY='mr@pre==MR0 && nc@pre==N0 && kc@pre==KC0 && a_stride@pre==SA0 && cm_stride@pre==SC0 && a@pre==BA0 && w@pre==BW0 && c@pre==BC0 && params@pre==BP0 && cn_stride@pre==32'

def split(s):
    parts=[];level=0;start=0
    for i,c in enumerate(s):
        if c in '([':level+=1
        elif c in ')]':level-=1
        elif c==','and level==0:parts.append(s[start:i].strip());start=i+1
    return parts+[s[start:].strip()]

def build(s,vlen=128,selected=None):
    original=tokens(s);clean=erase_comments(s);pos=s.index('void test_rvv(')
    invs=list(re.finditer(r'/\*@ Inv (.*?)\*/',s[pos:],re.S));assert len(invs)==24
    edits=[];sites=[]
    def add(at,text,role,nr,phase,**extra):
        if selected is not None and role not in selected:return
        edits.append((at,at,'\n/*@ Assert '+text+' */\n'))
        sites.append(dict(role=role,mr=nr,phase=phase,source_line=s[:at].count('\n')+1,assertion=text,**extra))
    for number,m in enumerate(invs):
        ordinal=number%6;nr=4-number//6;phase='main'if ordinal<3 else'tail'
        end=pos+m.end();at=re.search(r'while\s*\([^\n]+',clean[end:]).start()+end
        op=clean.index('{',at);close=closing(clean,op);inv=m[1]
        if ordinal in [0,3]:
            vl_decl=re.search(r'size_t\s+vl\s*=[^;]+;',clean[op+1:close]);assert vl_decl
            vl_end=op+1+vl_decl.end()
            exact_vl='vl==8 && nc>=16'if phase=='main'else'vl==Z::min(nc,8)'
            add(vl_end,exact_vl+' && 0<vl && vl<=8 && ('+inv+')','after-vl',nr,phase)
        if ordinal in [2,5]:
            add(op+1,'k>0 && ('+inv+')','scalar-entry',nr,phase)
            add(close+1,'k==0 && ('+inv+')','after-k',nr,phase)
        if ordinal not in [1,4]:continue
        old=re.search(r'/\*@ Assert (.*?)\*/',s[op+1:close],re.S);assert old
        old_start=op+1+old.start();old_end=op+1+old.end();base=old[1]
        # The current body cut must preserve the newly strengthened invariant too.
        if selected is None or 'sync-entry'in selected:
            replacement='/*@ Assert k>=16 && ('+inv+') */'
            edits.append((old_start,old_end,replacement))
            sites.append(dict(role='sync-entry',mr=nr,phase=phase,source_line=s[:old_start].count('\n')+1,assertion=replacement))
        quant,core=base.split(', ',1)
        pure,sp=core.split(' && input_rows',1);sp='input_rows'+sp
        ro=sp.split(' * UIntArray::full',1)[0]
        initial=re.findall(r'UIntArray::full\((\w+)\.s,\d+,(V\d_\d)\)',sp)
        assert len(initial)==nr*(2 if phase=='main'else 1)
        vals=dict(initial);types={x:('2'if phase=='main'else'4')for x,_ in initial}
        histories=[];extra_vars=[];scalarfacts=[];events=[];fmas=0
        def fresh(prefix):
            nm='J46'+prefix+str(len(extra_vars));extra_vars.append(nm);return nm
        body=clean[old_end:close]
        event_re=re.compile(r'vfloat32m([24])_t\s+(\w+)\s*;|\bfloat\s+(av\w+\s*=[^;]+);|qcp_p_(\w+)\(([^;]*?)\)\s*;',re.S)
        for ev in event_re.finditer(body):
            absolute=old_end+ev.end()
            if ev[1]:
                types[ev[2]]=ev[1];vals[ev[2]]=None
            elif ev[3]:
                for assignment in split(ev[3]):
                    sm=re.fullmatch(r'(av\w+)\s*=\s*ak(\d)(?:\[(\d+)\])?',assignment.strip());assert sm,assignment
                    scalarfacts += [sm[1]+'==Znth((KC0-k)/4+'+(sm[3]or'0')+',Znth('+sm[2]+',A,nil),fp32_zero)',
                                    'bits32('+sm[1]+')==bits32(Znth((KC0-k)/4+'+(sm[3]or'0')+',Znth('+sm[2]+',A,nil),fp32_zero))']
            else:
                fn=ev[4];args=split(ev[5]);dst=args[0].lstrip('& ').strip();assert dst in types,(fn,dst)
                if fn.startswith('copy_'):
                    vals[dst]=vals[args[1].lstrip('& ').strip()]
                    if fmas and fmas%(nr*(2 if phase=='main'else 1))==0 and fmas<4*nr*(2 if phase=='main'else 1):
                        count=fmas//(nr*(2 if phase=='main'else 1))
                        extras=' '.join('('+x+':list Z)'for x in extra_vars)
                        head=quant+' '+extras+', '+ENTRY+' && '+('nc<=N0%16 && 'if phase=='tail'else'')+pure
                        constraints=histories+scalarfacts
                        spatial=[ro]+['UIntArray::'+('undef_full('+x+'.s,'+str(vlen//(16 if types[x]=='2'else 8))+')'if val is None else'full('+x+'.s,'+str(vlen//(16 if types[x]=='2'else 8))+','+val+')')for x,val in vals.items()]
                        assertion=head+' && '+' && '.join(constraints)+' && '+' * '.join(spatial)
                        add(absolute,assertion,'unroll-stage',nr,phase,stage=count,live_vectors=dict(vals),live_types=dict(types),history_constraints=list(histories),scalar_constraints=list(scalarfacts),logical_lists=len(initial)+len(extra_vars))
                else:
                    result=fresh('R');tail=fresh('T');cap=vlen//(16 if types[dst]=='2'else 8)
                    if fn.startswith('vle32_'):
                        original_event=s[old_end+ev.start():absolute]
                        where=re.search(r'/\*@ where (.*?)\*/',original_event,re.S);assert where,original_event
                        bindings=dict(x.split('=',1)for x in split(where[1]));bindings={k.strip():v.strip()for k,v in bindings.items()}
                        b,n,L=[bindings[x]for x in ['b','n','L']]
                        pointer=re.fullmatch(r'(w[01]?)(?:\s*\+\s*(\d+))?',args[1]);assert pointer,args[1]
                        address='((uintptr_t)'+pointer[1]+')'+('+4*'+pointer[2]if pointer[2]else'')
                        expr='rv_vle_f32_list(vl,sublist((('+address+')-('+b+'))/4,'+n+','+L+'))'
                    elif fn.startswith('vfmacc_'):
                        expr='rv_vfmacc_vf_list(vl,'+vals[args[1].lstrip('& ').strip()]+','+vals[args[3].lstrip('& ').strip()]+',bits32('+args[2]+'))';fmas+=1
                    else:raise ValueError(fn)
                    histories+=['Zlength('+tail+')=='+str(cap)+'-vl',result+'==app('+expr+','+tail+')'];vals[dst]=result
                    events.append(dict(function=fn,result=result,tail=tail))
        assert fmas==4*nr*(2 if phase=='main'else 1),(nr,phase,fmas)
    for a,b,t in sorted(edits,reverse=True):s=s[:a]+t+s[b:]
    assert tokens(s)==original
    return s,dict(C_tokens_unchanged=True,sites=sites,new_assertions=sum(a==b for a,b,_ in edits),strengthened_assertions=sum(a!=b for a,b,_ in edits))
