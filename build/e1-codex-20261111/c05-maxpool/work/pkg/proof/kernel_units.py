"""Comments on actual rule output; no executable C token is changed."""
from source_tokens import tokens
import re
from bridge.kernel_contract import PURE,NAMES,C017

def entry_geometry():
    return re.sub(r'\b('+'|'.join(NAMES)+r')\b',lambda m:m.group(1)+'@pre',PURE)

def neon_first_rows(body):
    raw=body;cuts=[]
    split=body.index('    for (size_t k')
    # Normalize only the signed-off first-pass alpha names while building cuts.
    names=['i'+str(j) for j in range(9)]+['o','c']
    first=body[:split]
    for n in names:first=re.sub(r'\bfirst_'+n+r'\b',n,first)
    body,suffix=first,body[split:]
    pixel='(output_pixels@pre-output_pixels)'
    old_pixel='mp_pixel_before(F,PT,old,input@pre,input_offset@pre,input_pixel_stride,input_increment,output@pre,output_increment,kernel_elements,channels,'+pixel+',lo,hi)'
    fixed=[n for n in NAMES if n not in ['output_pixels','input','input_offset','output']]
    outer=' && '.join(n+'=='+n+'@pre'for n in fixed)+' && '+entry_geometry()+\
        ' && 0<output_pixels && output_pixels<=output_pixels@pre && '+\
        'input==mp_table_at(input@pre,input_increment,'+pixel+') && '+\
        'input_offset==mp_offset_at(input_offset@pre,input_pixel_stride,'+pixel+') && '+\
        'output==mp_output_at(output@pre,output_increment,'+pixel+')'
    vectors='UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi))'
    readonly='mp_data(F) * mp_uninit(U)'
    full='mp_input_mem(F,U,PT) * '+vectors+' * mp_out(W,'+old_pixel+')'
    def insert(anchor,formula,after=False,kind='Assert'):
        nonlocal body
        assert body.count(anchor)==1,(anchor,body.count(anchor))
        ann='/*@ '+kind+' '+formula+' */'
        body=body.replace(anchor,anchor+'\n'+ann if after else ann+'\n'+anchor)
        cuts.append(dict(anchor=anchor,annotation=ann,position='after'if after else'before'))
    def pointers(n):
        return ' && '.join('i'+str(t)+'==mp_row_pointer(PT,input,kernel_elements,0,'+str(t)+')'for t in range(n))
    line='    const float* i0 = *i; i += 1;'
    insert(line,outer+' && i==input && '+readonly+' * '+vectors+' * mp_out(W,'+old_pixel+') * '+
        'store(i,void*,mp_ptr_get(PT,input)) * mp_ptr_data(mp_ptr_pop(PT,input))')
    insert(line,outer+' && i==mp_table_read_cursor(input,kernel_elements,0,1) && '+pointers(1)+' && '+full,True)
    for j in range(1,9):
        read='i'+str(j)+' = *i; i += 1;'
        insert(read,outer+' && '+str(j)+'<kernel_elements && i==mp_table_read_cursor(input,kernel_elements,0,'+str(j)+') && '+pointers(j)+' && '+
            readonly+' * '+vectors+' * mp_out(W,'+old_pixel+') * undef_data_at(&i'+str(j)+',void*) * '+
            'store(i,void*,mp_ptr_get(PT,i)) * mp_ptr_data(mp_ptr_pop(PT,i))')
        whole='    if ('+str(j)+' < kernel_elements) { '+read+' } else { i'+str(j)+' = i0; }'
        # The inserted comment now lies inside this exact original if body.
        ann=cuts[-1]['annotation'];whole=whole.replace(read,ann+'\n'+read)
        insert(whole,outer+' && i==mp_table_read_cursor(input,kernel_elements,0,'+str(j+1)+') && '+pointers(j+1)+' && '+full,True)
    done='(channels-c)'
    partial='mp_pass_partial(F,PT,'+old_pixel+',input,input_offset,output,kernel_elements,channels,0,'+done+',lo,hi)'
    inv=outer+' && i==mp_table_cursor(input,kernel_elements,0) && 0<=c && c<=channels && '+\
        '(channels-c)%4==0 && o==mp_output_cursor(output,'+done+') && '+\
        ' && '.join('i'+str(t)+'==mp_row_cursor(PT,input,input_offset,kernel_elements,0,'+str(t)+','+done+')'for t in range(9))+\
        ' && mp_input_mem(F,U,PT) * '+vectors+' * mp_out(W,'+partial+')'
    insert('\n    for (; c >= 4; c -= 4) {',inv,kind='Inv Assert')
    active=outer+' && i==mp_table_cursor(input,kernel_elements,0) && 4<=c && c<=channels && (channels-c)%4==0 && o==mp_output_cursor(output,'+done+')'
    def loaded(t):
        return 'UIntArray::full(vi'+str(t)+'.s,4,n_vld1q_f32(mp_values4(F,mp_row_cursor(PT,input,input_offset,kernel_elements,0,'+str(t)+','+done+'))))'
    tailpos=body.index('    if (c != 0)')
    body,tailbody=body[:tailpos],body[tailpos:]
    for j in range(9):
        # Previously loaded rows have already advanced four elements.
        state=active+' && '+' && '.join('i'+str(t)+'==mp_row_cursor(PT,input,input_offset,kernel_elements,0,'+str(t)+','+done+(' +4' if t<j else '')+')'for t in range(9))
        regs=' * '.join([vectors]+[loaded(t) for t in range(j)]+['UIntArray::undef_full(vi'+str(j)+'.s,4)'])
        footprint='mp_ptr_data(PT) * mp_out(W,'+partial+') * mp_input_rest4(F,U,i'+str(j)+') * FloatArray::mixed_full(i'+str(j)+',4,mp_input_cells4(F,i'+str(j)+'))'
        anchor='      qcpo_vld1q_f32(&vi'+str(j)+', i'+str(j)+');'
        insert(anchor,state+' && '+regs+' * '+footprint)
        # Bind the load window explicitly, leaving no array-base search.
        body=body.replace(anchor,anchor[:-1]+' /*@ where base=i'+str(j)+',n=4,idx=0,S=mp_input_cells4(F,i'+str(j)+') */;')

    store='      qcpo_vst1q_f32(o, &vacc);'
    store_state=active+' && '+' && '.join('i'+str(t)+'==mp_row_cursor(PT,input,input_offset,kernel_elements,0,'+str(t)+','+done+'+4)'for t in range(9))
    scratch=re.findall(r'float32x4_t (\w+);',body[body.index('    for (; c >= 4;'):body.index(store)])
    scratch=[n for n in scratch if n not in ['vacc','qcpv_t1','qcpv_t2']]
    store_regs=' * '.join([vectors,'UIntArray::full(vacc.s,4,mp_neon_pass_vector(F,PT,input,input_offset,kernel_elements,0,'+done+',lo,hi))']+['UIntArray::undef_full('+n+'.s,4)'for n in scratch])
    insert(store,store_state+' && mp_input_mem(F,U,PT) * '+store_regs+' * FloatArray::undef_full(o,4) * mp_write_rest(W,'+partial+',o,4)')
    body=body.replace(store,store[:-1]+' /*@ where m=4 */;')
    fullbody=body
    body=tailbody
    tail_state=outer+' && i==mp_table_cursor(input,kernel_elements,0) && 0<c && c<4 && c<=channels && (channels-c)%4==0 && o==mp_output_cursor(output,'+done+') && '+' && '.join('i'+str(t)+'==mp_row_cursor(PT,input,input_offset,kernel_elements,0,'+str(t)+','+done+')'for t in range(9))
    def tailrow(t):return 'mp_row_cursor(PT,input,input_offset,kernel_elements,0,'+str(t)+','+done+')'
    for j in range(9):
        exist=('exists '+' '.join('(R'+str(t)+':list Z)'for t in range(j))+', ')if j else''
        rels=' && '.join('n_vld1q_f32_mix_rel(0,mp_input_cells4(F,'+tailrow(t)+'),R'+str(t)+')'for t in range(j))
        regs=' * '.join([vectors]+['UIntArray::full(vi'+str(t)+'.s,4,R'+str(t)+')'for t in range(j)]+['UIntArray::undef_full(vi'+str(j)+'.s,4)'])
        footprint='mp_ptr_data(PT) * mp_out(W,'+partial+') * mp_input_rest4(F,U,i'+str(j)+') * FloatArray::mixed_full(i'+str(j)+',4,mp_input_cells4(F,i'+str(j)+'))'
        anchor='      qcpo_vld1q_f32(&vi'+str(j)+', i'+str(j)+');'
        insert(anchor,exist+tail_state+(' && '+rels if rels else'')+' && '+regs+' * '+footprint)
        body=body.replace(anchor,anchor[:-1]+' /*@ where base=i'+str(j)+',n=4,idx=0,S=mp_input_cells4(F,i'+str(j)+') */;')
    store='      float32x2_t vacc_lo;'
    scratch=re.findall(r'float32x4_t (\w+);',body[:body.index(store)])
    scratch=[n for n in scratch if n not in ['vacc','qcpv_t3','qcpv_t4']]
    store_regs=' * '.join([vectors,'UIntArray::full(vacc.s,4,V)']+['UIntArray::undef_full('+n+'.s,4)'for n in scratch])
    insert(store,'exists (V:list Z), '+tail_state+' && mp_neon_active(F,PT,input,input_offset,kernel_elements,0,'+done+',c,lo,hi,V) && mp_input_mem(F,U,PT) * '+store_regs+' * FloatArray::undef_full(o,c) * mp_write_rest(W,'+partial+',o,c)')
    from kernel_neon_more import annotate
    suffix,more=annotate(suffix,outer,vectors,old_pixel,cuts);cuts+=more
    firstbody=fullbody+body
    def rename(text):
        return re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:'first_'+m.group(1),text)
    firstbody=rename(firstbody)
    first_count=len(cuts)-len(more)
    for c in cuts[:first_count]:
        c['anchor']=rename(c['anchor']);c['annotation']=rename(c['annotation'])
    body=firstbody+suffix
    bottom=outer.replace('0<output_pixels &&','0<=output_pixels &&')+' && output_pixels<output_pixels@pre && '+full
    last='  } while (output_pixels != 0);'
    assert body.count(last)==1
    ann='/*@ Inv Assert '+bottom+' */'
    body=body.replace(last,'  }\n'+ann+'\n  while (output_pixels != 0);');cuts.append(dict(anchor=last,annotation=ann))
    assert tokens(body)==tokens(raw)
    return body,cuts

def initial_parameters(isa,body,vlen=128):
    raw=body;cuts=[]
    pure=('vsl_ok('+str(vlen//4)+',vf) && ' if isa=='rvv'else'')+' && '.join(n+'=='+n+'@pre'for n in NAMES)+' && '+PURE
    base='mp_uninit(U) * mp_ptr_data(PT) * mp_out(W,old)'
    def before(anchor,formula):
        nonlocal body
        assert body.count(anchor)==1,(anchor,body.count(anchor))
        if isa=='rvv':
            at=formula.rfind(' && ')
            formula=formula[:at]+' && '+C017+formula[at:]
        ann='/*@ Assert '+formula+' */';body=body.replace(anchor,ann+'\n'+anchor)
        cuts.append(dict(anchor=anchor,annotation=ann))
    def borrowed(which,value,extra=''):
        field='&(params->scalar.'+which+')'
        return pure+extra+' && '+base+' * mp_data(mp_fpop(F,'+field+')) * store('+field+',float,'+value+')'
    if isa=='neon':
        before('  qcpo_vdupq_n_f32(&vmin, params->scalar.min);',
            borrowed('min','lo')+' * UIntArray::undef_full(vmin.s,4)')
        before('  qcpo_vdupq_n_f32(&vmax, params->scalar.max);',
            borrowed('max','hi')+' * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) * UIntArray::undef_full(vmax.s,4)')
        before('  do {',pure+' && mp_input_mem(F,U,PT) * mp_out(W,old) * '+
            'UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi))')
        body,more=neon_first_rows(body);cuts+=more
    else:
        body=body.replace('__riscv_vsetvl_e32m8(c);','__riscv_vsetvl_e32m8(c) /*@ where vf=vf */;')
        before('  const float vmin = params->scalar.min;',borrowed('min','lo'))
        before('  const float vmax = params->scalar.max;',borrowed('max','hi',' && bits32(vmin)==bits32(lo)'))
        before('  do {',pure+' && bits32(vmin)==bits32(lo) && bits32(vmax)==bits32(hi) && '+
            'mp_input_mem(F,U,PT) * mp_out(W,old)')
        from kernel_rvv_units import annotated
        body,more=annotated(body,vlen);cuts+=more
    assert tokens(body)==tokens(raw)
    return body,cuts
