"""Annotation-only later-group table reads and channel invariants."""
from source_tokens import tokens

def annotate(body,outer,vectors,old_pixel,templates):
    raw=body;cuts=[]
    saved=['first_i'+str(j) for j in range(9)]+['first_o','first_c']
    frame=' * '.join('undef_data_at(&'+n+','+('unsigned long long'if n=='first_c'else'void*')+')'for n in saved)

    gstate='0<=g && g<=mp_extra_groups(kernel_elements) && k==mp_k_after(kernel_elements,g)'
    group='(g+1)'
    complete='mp_pass_complete(F,PT,'+old_pixel+',input,input_offset,output,kernel_elements,channels,g,lo,hi)'
    full='mp_input_mem(F,U,PT) * '+vectors+' * mp_out(W,'+complete+')'
    head='exists (g:Z), '+outer+' && '+gstate
    current=head+' && 0<k'
    def insert(anchor,formula,after=False,kind='Assert'):
        nonlocal body
        assert body.count(anchor)==1,(anchor,body.count(anchor))
        formula=formula+' * '+frame
        ann='/*@ '+kind+' '+formula+' */';body=body.replace(anchor,anchor+'\n'+ann if after else ann+'\n'+anchor)
        cuts.append(dict(anchor=anchor,annotation=ann))
    loop='    for (size_t k = kernel_elements > 9 ? kernel_elements - 9 : 0;'
    insert(loop,head+' && i==mp_table_cursor(input,kernel_elements,g) && '+full,kind='Inv Assert')
    def ptrs(n):return ' && '.join('i'+str(t)+'==mp_row_pointer(PT,input,kernel_elements,'+group+','+str(t)+')'for t in range(n))
    line='      const float* i0 = *i; i += 1;'
    insert(line,current+' && i==mp_table_cursor(input,kernel_elements,g) && mp_data(F) * mp_uninit(U) * '+vectors+' * mp_out(W,'+complete+') * store(i,void*,mp_ptr_get(PT,i)) * mp_ptr_data(mp_ptr_pop(PT,i))')
    insert(line,current+' && i==mp_table_read_cursor(input,kernel_elements,'+group+',1) && '+ptrs(1)+' && '+full,True)
    for j in range(1,9):
        read='i'+str(j)+' = *i; i += 1;'
        insert(read,current+' && '+str(j)+'<k && i==mp_table_read_cursor(input,kernel_elements,'+group+','+str(j)+') && '+ptrs(j)+' && mp_data(F) * mp_uninit(U) * '+vectors+' * mp_out(W,'+complete+') * undef_data_at(&i'+str(j)+',void*) * store(i,void*,mp_ptr_get(PT,i)) * mp_ptr_data(mp_ptr_pop(PT,i))')
        whole='      if ('+str(j)+' < k) { '+cuts[-1]['annotation']+'\n'+read+' } else { i'+str(j)+' = i0; }'
        insert(whole,current+' && i==mp_table_read_cursor(input,kernel_elements,'+group+','+str(j+1)+') && '+ptrs(j+1)+' && '+full,True)
    done='(channels-c)'
    partial='mp_pass_partial(F,PT,'+old_pixel+',input,input_offset,output,kernel_elements,channels,'+group+','+done+',lo,hi)'
    channel=current+' && i==mp_table_cursor(input,kernel_elements,'+group+') && 0<=c && c<=channels && (channels-c)%4==0 && o==mp_output_cursor(output,'+done+') && '+' && '.join('i'+str(t)+'==mp_row_cursor(PT,input,input_offset,kernel_elements,'+group+','+str(t)+','+done+')'for t in range(9))+' && mp_input_mem(F,U,PT) * '+vectors+' * mp_out(W,'+partial+')'
    insert('      for (; c >= 4; c -= 4) {',channel,kind='Inv Assert')
    # Replay the same window cuts in the later full/tail channel paths.
    def translated(annotation):
        text=annotation.removeprefix('/*@ Assert ').removesuffix(' */')
        text=text.replace('mp_out(W,'+old_pixel+')','mp_out(W,'+complete+')')
        for a,b in [('input,kernel_elements,0,','input,kernel_elements,'+group+','),('input,kernel_elements,0)','input,kernel_elements,'+group+')'),('input,input_offset,kernel_elements,0,','input,input_offset,kernel_elements,'+group+','),('kernel_elements,channels,0,','kernel_elements,channels,'+group+',')]:text=text.replace(a,b)
        text=text.replace('qcpv_h1','qcpv_h3').replace('qcpv_h2','qcpv_h4')
        if text.startswith('exists '):
            text='exists (g:Z) '+text[len('exists '):]
            k=text.index(', ');text=text[:k+2]+gstate+' && 0<k && '+text[k+2:]
        else:text='exists (g:Z), '+gstate+' && 0<k && '+text
        return text
    marker='      if (c != 0)'
    split=body.index(marker);fullbody,tailbody=body[:split],body[split:]
    selected=[c for c in templates if c['anchor'].startswith('      qcpo_vld1q_f32(&vi')]
    assert len(selected)==18
    for part,entries in [('full',selected[:9]),('tail',selected[9:])]:
        body=fullbody if part=='full'else tailbody
        for c in entries:
            anchor='  '+c['anchor'];insert(anchor,translated(c['annotation']))
            j=anchor.split('&vi',1)[1].split(',',1)[0]
            body=body.replace(anchor,anchor[:-1]+' /*@ where base=i'+j+',n=4,idx=0,S=mp_input_cells4(F,i'+j+') */;')
        # Before reading old output, return the final borrowed input window.
        exists='exists (g:Z)'
        if part=='tail':exists+=' '+' '.join('(R'+str(t)+':list Z)'for t in range(9))
        cond=outer+' && '+gstate+' && 0<k && i==mp_table_cursor(input,kernel_elements,'+group+') && '+('4<=c'if part=='full'else'0<c && c<4')+' && c<=channels && (channels-c)%4==0 && o==mp_output_cursor(output,'+done+')'
        cond+=' && '+' && '.join('i'+str(t)+'==mp_row_cursor(PT,input,input_offset,kernel_elements,'+group+','+str(t)+','+done+(' +4'if part=='full'else'')+')'for t in range(9))
        if part=='full':
            regs=' * '.join('UIntArray::full(vi'+str(t)+'.s,4,n_vld1q_f32(mp_values4(F,mp_row_cursor(PT,input,input_offset,kernel_elements,'+group+','+str(t)+','+done+'))))'for t in range(9))
        else:
            cond+=' && '+' && '.join('n_vld1q_f32_mix_rel(0,mp_input_cells4(F,mp_row_cursor(PT,input,input_offset,kernel_elements,'+group+','+str(t)+','+done+')),R'+str(t)+')'for t in range(9))
            regs=' * '.join('UIntArray::full(vi'+str(t)+'.s,4,R'+str(t)+')'for t in range(9))
        prev='        qcpo_vld1q_f32(&vprev, o);'
        insert(prev,exists+', '+cond+' && mp_input_mem(F,U,PT) * '+vectors+' * '+regs+' * UIntArray::undef_full(vprev.s,4) * FloatArray::mixed_full(o,4,mp_output_cells4('+partial+',o)) * mp_write_rest(W,'+partial+',o,4)')
        body=body.replace(prev,prev[:-1]+' /*@ where base=o,n=4,idx=0 */;')
        cs=next(c for c in templates if c['anchor']==('      qcpo_vst1q_f32(o, &vacc);'if part=='full'else'      float32x2_t vacc_lo;'))
        formula=translated(cs['annotation'])+' * UIntArray::undef_full(vprev.s,4) * UIntArray::undef_full(vmax012345678.s,4)'
        insert('  '+cs['anchor'],formula)
        if part=='full':fullbody=body
        else:tailbody=body
    body=fullbody+tailbody
    assert tokens(body)==tokens(raw)
    return body,cuts
