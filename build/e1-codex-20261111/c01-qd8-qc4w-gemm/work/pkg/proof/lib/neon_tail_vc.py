"""Checked tail-store view lemma and original NEON loop-exit VC.
Only constant-size register views are reduced; FP observations use the checked
all-binary32 pipeline bridge, with every original premise retained.
"""
import re

def app(xs):
    assert xs
    return xs[0] if len(xs)==1 else '(app '+xs[0]+' '+app(xs[1:])+')'

def abstract_clamps(s):
    while '(n_vminq_f32' in s:
        start=s.index('(n_vminq_f32');depth=0
        for end in range(start,len(s)):
            if s[end]=='(':depth+=1
            if s[end]==')':depth-=1
            if depth==0:break
        old=s[start:end+1]
        rf=re.search(r'\bR_[5678]\b',old)[0]
        s=s[:start]+'V'+str(int(rf[2:])-5)+s[end+1:]
    return s

def tail_output_proof(goal,name,prop):
    match=re.fullmatch(r'test_neon_entail_wit_15_(\d+)',prop)
    if not match or int(match[1])==1:return None
    chunk=re.search(r'Definition '+prop+r' :=(.*?)(?=\nDefinition |\nModule Type)',goal,re.S)[1]
    chunk=re.sub(r'\bR_(10|12|14|16)\b',lambda m:'R_'+str(int(m[1])//2),chunk)
    pre=chunk.split('|--',1)[0];rows=[]
    tilevars=set(re.findall(r'panel_at \(Ps\) \((\w+)\)',pre));assert len(tilevars)==1
    tilevar=next(iter(tilevars))
    for line in pre.splitlines():
        if 'FloatArray.full' in line and 'Out' in line and 'n_vst' in line:
            m=re.search(r'FloatArray.full (.*?) ([124]) (\(n_vst.*)',line)
            value=m[3].strip()[:-1].strip();addr=re.sub(r'sizeof\s*\(FLOAT\)','4',m[1]);rows.append((addr,int(m[2]),value))
    rows.reverse();width=sum(x[1] for x in rows);assert 0<width<16
    bits={int(k):int(v) for k,v in re.findall(r'Z.land Cols ([1248])\) = (\d+)',pre)}
    assert len(bits)==4 and sum(bits.values())==width
    vals=[r[2] for r in rows]
    raw=[abstract_clamps(v) for v in vals]
    raw_full=['(n_vst1q_f32 V%d)'%g for g in range(4)]
    code='Lemma tail_raw : forall (V0 V1 V2 V3:list Z), '+app(raw)+'=sublist 0 '+str(width)+' '+app(raw_full)+'.\nProof. intros;reflexivity. Qed.\n'
    code+='Lemma '+name+' : '+prop+'.\nProof. unfold '+prop+';left;intros;normalize_neon_mixed.\n'
    if tilevar!='t':code+=' rename '+tilevar+' into t.\n'
    code+=' capacity_pre_facts;word_normalize;repeat rewrite neon_dup_input_scale in *.\n'
    code+=' assert(HCols:Cols='+str(width)+') by lia;rewrite HCols in *;clear HCols.\n'
    for g,(rm,rf) in enumerate(zip(['R','R_2','R_3','R_4'],['R_5','R_6','R_7','R_8'])):
        code+=f' pose proof(neon_stored_group_related K (panel_at Ps t) zp A inv lo hi {g} {rm} {rf} ltac:(lia) ltac:(assumption) ltac:(assumption)) as HG{g}.\n'
    full=['(n_vst1q_f32(n_vminq_f32(n_vmaxq_f32 R_%d(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi)))'%(g+5) for g in range(4)]
    groups=['(vgen 4(fun j=>lane_value K (panel_at Ps t) zp (4*%d+j) A inv lo hi))'%g for g in range(4)]
    code+=' assert(HAll:Forall2 ObservationFacts.fp_observed '+app(full)+' '+app(groups)+') by(repeat apply Forall2_app;assumption).\n'
    code+=' rewrite (vgen16_four_groups(fun j=>lane_value K (panel_at Ps t) zp j A inv lo hi)) in HAll.\n'
    code+=' assert(HT:0<=t) by(pose proof(tile_done_nonnegative N nc ltac:(lia));lia).\n'
    code+=' pose proof(observed_sublist 0 '+str(width)+' _ _ HAll) as HObserved.\n'
    code+=f' rewrite (reference_tile_prefix {width} K N t zp A Ps inv lo hi ltac:(lia) ltac:(lia) ltac:(lia)) in HObserved.\n'
    clamp=['(n_vminq_f32(n_vmaxq_f32 R_%d(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi))'%(g+5) for g in range(4)]
    code+=' rewrite <-(tail_raw '+' '.join(clamp)+') in HObserved.\n'
    code+=' repeat match goal with |-context[FloatArray.undef_full ?p ?r]=>let E:=fresh "ZeroRest" in assert(E:r=0) by lia;rewrite E;rewrite FloatArray.undef_full_empty end.\n'
    offsets=[];off=0
    for addr,n,v in rows:
        offsets.append(off);base='Out' if off==0 else '(Out+4*%d)'%off
        if addr!=base:code+=' replace ('+addr+') with '+base+' by ring.\n'
        off+=n
    accn=rows[-1][1];acc=rows[-1][2]
    for i in reversed(range(len(rows)-1)):
        addr,n,v=rows[i];off=offsets[i];base='Out' if off==0 else '(Out+4*%d)'%off
        nextbase='(Out+4*%d)'%offsets[i+1]
        code+=' replace '+nextbase+' with ('+base+'+4*'+str(n)+') by ring.\n'
        code+=f' pose proof(full_float_pair {base} {n} {n+accn} {v} {acc} ltac:(lia)) as HM{i}.\n'
        code+=f' replace ({n+accn}-{n}) with {accn} in HM{i} by lia;fsep_apply HM{i}.\n'
        acc='(app '+v+' '+acc+')';accn+=n
    code+=' assert(HE16:(N-nc) mod 16=0) by(unfold tile_progress_ok in *;intuition lia).\n'
    code+=' destruct(active_tile_bounds N nc ltac:(lia) HE16) as [HTile HDone].\n'
    code+=f' assert(HWidth:tile_width_ok N t {width}) by(unfold tile_width_ok;split;[lia|rewrite Z.min_r by lia;lia]).\n'
    code+=' unfold cell_stride in *.\n'
    code+=' assert(HOut:Out=cb+4*(t*(S/4))) by lia;rewrite HOut.\n'
    code+=f' sep_apply(close_observed_reference_window cb N S t {width} K zp A Ps inv lo hi O0 Old {acc} ltac:(unfold domain in *;lia) HWidth ltac:(lia) ltac:(lia) ltac:(assumption) HObserved).\n'
    code+=' assert(HPanel:0<=t<Zlength Ps) by(unfold domain in *;intuition lia).\n'
    code+=' pose proof(proj2(open_panel K Wbase Ps t HPanel)) as HPack;unfold block in HPack.\n'
    code+=' repeat progress match type of HPack with |context[?P ** (?Q ** ?RR)]=>rewrite(logic_equiv_sepcon_assoc P Q RR) in HPack end;fsep_apply HPack.\n'
    code+=' Exists (t+1).\n'
    code+=f' assert(HFinal:tile_done N 0=t+1) by(unfold tile_done;symmetry;apply Z.div_unique with(r:={width}-1);nia).\n'
    code+=' rewrite HFinal;unfold pointer_state_ok,tile_progress_ok,panel_bytes in *.\n'
    code+=' entailer_with ltac:(first[reflexivity|assumption|lia|ring|nia]);try tauto;try nia.\nQed.\n'
    return code

def undef_normalizations(goal,prop):
    """Prove arithmetic equality of the single remaining output-array view."""
    definition=prop+'_aux' if 'Definition '+prop+'_aux :=' in goal else prop
    m=re.search(r'Definition '+definition+r' :=(.*?)(?=\nDefinition |\nModule Type)',goal,re.S)
    if not m or '|--' not in m[1]:return ''
    pre,post=m[1].split('|--',1)
    def terms(s):
        out=[]
        for line in s.splitlines():
            if 'FloatArray.undef_full' not in line:continue
            tail=line.split('FloatArray.undef_full',1)[1];args=[];pos=0
            for _ in range(2):
                while pos<len(tail) and tail[pos].isspace():pos+=1
                start=pos
                if tail[pos]=='(':
                    depth=0
                    while pos<len(tail):
                        if tail[pos]=='(':depth+=1
                        elif tail[pos]==')':depth-=1
                        pos+=1
                        if depth==0:break
                else:
                    mm=re.match(r'\w+',tail[pos:]);assert mm;pos+=len(mm[0])
                arg=tail[start:pos]
                arg=re.sub(r'sizeof\s*\(FLOAT\)','4',arg)
                args.append(arg)
            out.append(args)
        return out
    a,b=terms(pre),terms(post)
    if len(a)!=1 or len(b)!=1:return ''
    code=''
    for x,y in zip(a[0],b[0]):
        if re.sub(r'\s+','',x)!=re.sub(r'\s+','',y):code+='replace ('+x+') with ('+y+') by first[ring|lia];'
    return code
