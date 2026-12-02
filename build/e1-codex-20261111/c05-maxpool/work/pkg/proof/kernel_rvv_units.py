"""Annotation-only borrowed windows for the optimized RVV main body."""
import re
from source_tokens import tokens
from bridge.kernel_contract import PURE,NAMES,C017

def annotated(body,vlen):
    raw=body;cuts=[];cap=vlen//4
    pixel='(output_pixels@pre-output_pixels)'
    fixed=[n for n in NAMES if n not in ['output_pixels','input','input_offset','output']]
    entry=re.sub(r'\b('+'|'.join(NAMES)+r')\b',lambda m:m.group(1)+'@pre',PURE)
    outer='vsl_ok('+str(cap)+',vf) && '+' && '.join(n+'=='+n+'@pre'for n in fixed)+' && '+entry+' && 0<output_pixels && output_pixels<=output_pixels@pre && input==mp_table_at(input@pre,input_increment,'+pixel+') && input_offset==mp_offset_at(input_offset@pre,input_pixel_stride,'+pixel+') && output==mp_output_at(output@pre,output_increment,'+pixel+') && bits32(vmin)==bits32(lo) && bits32(vmax)==bits32(hi)'
    old='mp_pixel_before(F,PT,old,input@pre,input_offset@pre,input_pixel_stride,input_increment,output@pre,output_increment,kernel_elements,channels,'+pixel+',lo,hi)'
    partial='mp_final_partial(F,PT,'+old+',input,input_offset,output,kernel_elements,channel_chunk_offset,lo,hi)'
    stream=outer+' && 0<c && c<=channels && channel_chunk_offset==channels-c && out_ptr==mp_output_cursor(output,channel_chunk_offset)'
    core=stream+' && 1<=vl && vl<=c && vl<='+str(cap)+' && k_ptr_base==input && total_byte_offset==mp_u64(input_offset+channel_chunk_offset*4)'
    frame='mp_input_mem(F,U,PT) * mp_out(W,'+partial+')'
    def insert(anchor,formula,kind='Assert'):
        nonlocal body
        assert body.count(anchor)==1,(anchor,body.count(anchor))
        at=formula.rfind(' && ')
        formula=formula[:at]+' && '+re.sub(r'\b('+'|'.join(NAMES)+r')\b',lambda m:m.group(1)+'@pre',C017)+formula[at:]
        ann='/*@ '+kind+' '+formula+' */'
        body=body.replace(anchor,ann+'\n'+anchor);cuts.append(dict(anchor=anchor,annotation=ann))
    insert('    while (c > 0) {',outer+' && 0<=c && c<=channels && channel_chunk_offset==channels-c && out_ptr==mp_output_cursor(output,channel_chunk_offset) && '+frame,kind='Inv Assert')
    table0='      const char* i0_base = (const char*) k_ptr_base[0];'
    insert(table0,core+' && mp_data(F) * mp_uninit(U) * mp_out(W,'+partial+') * store(k_ptr_base+0,void*,mp_ptr_get(PT,input)) * mp_ptr_data(mp_ptr_pop(PT,input))')
    rowzero=' && i0_base==mp_ptr_get(PT,input)'
    def addr(row):return 'mp_rvv_row_cursor(PT,input,input_offset,'+row+',channel_chunk_offset)'
    def borrow(row):
        p=addr(row)
        return 'mp_ptr_data(PT) * mp_uninit(U) * mp_out(W,'+partial+') * FloatArray::full('+p+',vl,mp_read_values(F,'+p+',vl)) * mp_read_rest(F,'+p+',vl)'
    insert('      qcp_p_vle32_v_f32m8(&vacc, (const float*) (i0_base + total_byte_offset), vl);',core+rowzero+' && (i0_base+total_byte_offset)=='+addr('0')+' && UIntArray::undef_full(vacc.s,'+str(cap)+') * '+borrow('0'))
    common=core+rowzero+' && 1<=k && k<=mp_pointer_count(kernel_elements)'
    def acc(processed):return 'mp_rvv_acc_rel(F,PT,input,input_offset,channel_chunk_offset,vl,'+processed+',V)'
    def packet(processed,heap,temps=()):
        return 'exists (V:list Z), '+common+' && '+acc(processed)+' && UIntArray::full(vacc.s,'+str(cap)+',V) * '+heap+''.join(' * UIntArray::undef_full('+n+'.s,'+str(cap)+')'for n in temps)
    insert('      for (; k + 3 < kernel_elements; k += 4) {',packet('k',frame),kind='Inv Assert')
    # The four pointer reads occur before their four vector loads.
    known=''
    for j in range(4):
        key='k'+('+'+str(j)if j else'')
        slot='(k_ptr_base+('+key+'))'
        heap='mp_data(F) * mp_uninit(U) * mp_out(W,'+partial+') * store('+slot+',void*,mp_ptr_get(PT,'+slot+')) * mp_ptr_data(mp_ptr_pop(PT,'+slot+'))'
        anchor='        const char* ik'+str(j)+'_base = (const char*) k_ptr_base['+key+'];'
        insert(anchor,packet('k',heap).replace(' && '+acc('k'),' && k+3<kernel_elements'+known+' && '+acc('k')))
        known+=' && ik'+str(j)+'_base==mp_ptr_get(PT,'+slot+')'
    for j in range(4):
        temp=2*j+2;names=['qcpv_t'+str(t)for t in range(1,temp+1)]
        anchor='        qcp_p_vle32_v_f32m8(&qcpv_t'+str(temp)+', (const float*) (ik'+str(j)+'_base + total_byte_offset), vl);'
        insert(anchor,packet('k'+('+'+str(j)if j else''),borrow('k'+('+'+str(j)if j else'')),names).replace(' && '+acc('k'+('+'+str(j)if j else'')),' && k+3<kernel_elements'+known+' && (ik'+str(j)+'_base+total_byte_offset)=='+addr('k'+('+'+str(j)if j else''))+' && '+acc('k'+('+'+str(j)if j else''))))
    insert('      for (; k < kernel_elements; k++) {',packet('k',frame),kind='Inv Assert')
    slot='(k_ptr_base+k)'
    heap='mp_data(F) * mp_uninit(U) * mp_out(W,'+partial+') * store('+slot+',void*,mp_ptr_get(PT,'+slot+')) * mp_ptr_data(mp_ptr_pop(PT,'+slot+'))'
    insert('        const char* ik_base = (const char*) k_ptr_base[k];',packet('k',heap).replace(' && '+acc('k'),' && k<kernel_elements && '+acc('k')))
    insert('        qcp_p_vle32_v_f32m8(&qcpv_t10, (const float*) (ik_base + total_byte_offset), vl);',packet('k',borrow('k'),['qcpv_t9','qcpv_t10']).replace(' && '+acc('k'),' && k<kernel_elements && ik_base==mp_ptr_get(PT,k_ptr_base+k) && (ik_base+total_byte_offset)=='+addr('k')+' && '+acc('k')))
    end=core+rowzero+' && k==mp_pointer_count(kernel_elements)'
    numeric='mp_rvv_numeric_floats(F,PT,input,input_offset,kernel_elements,channel_chunk_offset,vl,lo,hi)'
    rest='mp_write_rest(W,'+partial+',out_ptr,vl)'
    regs=' * '.join('UIntArray::undef_full('+n+'.s,'+str(cap)+')'for n in ['qcpv_t11','qcpv_t12'])
    insert('      qcp_p_vse32_v_f32m8(out_ptr, &vacc, vl);','exists (V:list Z), '+end+' && mp_rvv_clamp_rel(F,PT,input,input_offset,kernel_elements,channel_chunk_offset,vl,lo,hi,V) && mp_input_mem(F,U,PT) * '+rest+' * FloatArray::undef_full(out_ptr,vl) * UIntArray::full(vacc.s,'+str(cap)+',V) * '+regs)
    # The supported QCP do-while invariant location is between } and while.
    bottom=outer.replace('0<output_pixels &&','0<=output_pixels &&')+' && output_pixels<output_pixels@pre && mp_input_mem(F,U,PT) * mp_out(W,'+old+')'
    endloop='  } while (output_pixels != 0);'
    assert body.count(endloop)==1
    at=bottom.rfind(' && ')
    bottom=bottom[:at]+' && '+re.sub(r'\b('+'|'.join(NAMES)+r')\b',lambda m:m.group(1)+'@pre',C017)+bottom[at:]
    ann='/*@ Inv Assert '+bottom+' */'
    body=body.replace(endloop,'  }\n'+ann+'\n  while (output_pixels != 0);');cuts.append(dict(anchor=endloop,annotation=ann))
    assert tokens(body)==tokens(raw)
    return body,cuts
