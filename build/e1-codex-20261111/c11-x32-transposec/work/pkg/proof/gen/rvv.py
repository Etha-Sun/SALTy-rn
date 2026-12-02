#!/usr/bin/env python3
"""Annotate the unchanged lowered Bopt, then select the official ustride aliases."""
from pathlib import Path
import re
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import neon

PKG=Path(__file__).resolve().parents[2]
LIB=PKG/'contracts/unified'

def generate(vlen,out):
    N=vlen//16
    src=(PKG/'proof/lowered/rvv/x32-transposec.Bopt-rvv.lowered.c').read_text()
    src=src[src.index('void xnn_x32_transposec_ukernel__8xv2_rvv('):]
    sig,body=src.split('{',1);body='{'+body
    DOMAIN=f'xt_rdomain({N},BW,BH,IS,OS,PI,PO,vf,IN,OLD)'
    FP=DOMAIN+f' && vsl_ok({N},vf) && input==PI && output==PO && input_stride==IS && output_stride==OS && block_width==BW && block_height==BH'
    CONST='xt_rstrides(IS,OS,input_stride_u32,output_stride_u32)'
    def part(r='bh',vl='0',c='0'):return f'xt_rpart(IN,OLD,BW,BH,IS,OS,{r},{vl},{c})'
    def heap(cur,regs=()):return ' * '.join([f'UIntArray::full(PI,{neon.NI},IN)',f'UIntArray::mixed_full(PO,{neon.NO},{cur})',*regs])
    def cut(p,h,Ts=()):
        ex='exists '+' '.join(f'(T{t}:list Z)' for t in Ts)+', ' if Ts else ''
        return '/*@ Assert '+ex+p+' && '+h+' */\n'
    outer=FP+' && '+CONST+' && 0<=bh && bh<=BH && '+heap(part())
    row=FP+' && '+CONST+f' && 0<=bh && bh<BH && 1<=vl && vl<=BH-bh && vl<={N} && vl==vsl_app(vf,BH-bh)'
    ptrs='xt_rptr(PI,PO,bh,input_stride_u32,i_row,o_col)'
    inner=row+' && '+ptrs+' && 0<=bw && bw<=BW && bw%8==0 && '+heap(part('bh','vl','bw'))
    contract=('/*@ With (BW:Z) (BH:Z) (IS:Z) (OS:Z) (PI:Z) (PO:Z) (vf:Z->Z) (IN:list Z) (OLD:list (option Z))\n'
              ' Require '+neon.FP+f' && vsl_ok({N},vf) && input==PI && output==PO && input_stride==IS && output_stride==OS && block_width==BW && block_height==BH'+' && '+heap('OLD')+'\n Ensure '+heap('xt_result(IN,OLD,BW,BH,IS,OS)')+' */\n')
    body=body.replace('  assert(block_width','  '+cut(neon.FP+f' && vsl_ok({N},vf) && input==PI && output==PO && input_stride==IS && output_stride==OS && block_width==BW && block_height==BH && (BW==1 || 4*BH<=OS) && (BH==1 || 4*BW<=IS)',heap('OLD'))+'  assert(block_width',1)
    body=body.replace('  for (size_t bh = 0; bh < block_height; ) {','  /*@ Inv Assert '+outer+' */\n  for (size_t bh = 0; bh < block_height; ) {')
    body=body.replace('__riscv_vsetvl_e32m2(block_height - bh);','__riscv_vsetvl_e32m2(block_height - bh) /*@ where vf=vf */;')
    body=body.replace('    for (; bw + 8 <= block_width; bw += 8) {','    /*@ Inv Assert '+inner+' */\n    for (; bw + 8 <= block_width; bw += 8) {')
    body=body.replace('    // Column tail:', '    '+cut(row+' && '+ptrs+' && 0<=bw && bw<=BW && bw%8==0 && BW-bw<8',heap(part('bh','vl','bw')))+'    // Column tail:',1)
    body=body.replace('    bh += vl;', '    '+cut(row+' && '+ptrs+' && 0<=bw && bw<=BW && bw%8==0',heap(part('bh','vl','BW')))+'    bh += vl;')
    lines=body.splitlines(keepends=True);result=[];vec={};types={};tails={};mode='';case=None;count=0;cur='';cursor=0
    for line in lines:
        if '    for (; bw + 8' in line:
            mode='body';case=None;vec={};types={};tails={};cursor=0;cur=part('bh','vl','bw')
        mcase=re.search(r'case (\d+):',line)
        if mcase:
            mode='tail';case=int(mcase.group(1));vec={};types={};tails={};cursor=0;cur=part('bh','vl','bw')
        if line.strip()=='default:':mode=''
        if not mode:result.append(line);continue
        for ty,name in re.findall(r'\b(vuint32m2(?:x[234])?_t)\s+(\w+)\s*;',line):
            nf=re.search(r'x([234])',ty);types[name]=N*(int(nf.group(1)) if nf else 1)
        def pure():
            x=row+' && '+ptrs+' && 0<=bw && bw<=BW && bw%8==0 && xt_rcursor(i_row,o_col,bw,output_stride_u32,i_ptr,o_ptr)'
            x+=' && bw+8<=BW' if mode=='body' else f' && bw_tail==BW-bw && bw_tail=={case}'
            for t,nf in tails.items():x+=f' && Zlength(T{t})=={nf}*({N}-vl)'
            return x
        def regs():return [f'UIntArray::full({n}.s,{types[n]},{v})' for n,v in vec.items()]
        pat=r'(qcp_p_\w+)\(([^;]+?)\);';pos=0;chunks=[]
        for m in re.finditer(pat,line):
            chunks.append(line[pos:m.start()]);fn=m.group(1);a=[s.strip() for s in m.group(2).split(',')]
            if fn=='qcp_p_vse32_v_u32m2':
                dest=re.sub(r'([2-7]) \* output_stride_u32',r'unsigned_last_nbits(\1*output_stride_u32,64)',a[0]);v=a[1].lstrip('&');idx=f'(bh+(bw+{cursor})*(OS/4))'
                ps=pure()+f' && 0<={idx} && {idx}+vl<={neon.NO}'
                before=[f'UIntArray::full(PI,{neon.NI},IN)',*regs(),
                    f'UIntArray::mixed_full(PO,{idx},sublist(0,{idx},{cur}))',
                    f'UIntArray::undef_full({dest},vl)',
                    f'UIntArray::mixed_full(pointer_offset({dest},vl,unsigned int),{neon.NO}-{idx}-vl,sublist({idx}+vl,{neon.NO},{cur}))']
                chunks.append(cut(ps,' * '.join(before),tails))
                chunks.append(m.group());cur=f'xt_mput({cur},{idx},rv_vse_u32_list(vl,{vec[v]}))'
                chunks.append(cut(pure(),heap(cur,regs()),tails));cursor+=1
            else:
                target=a[0].lstrip('&');chunks.append(m.group())
                if fn.startswith('qcp_p_vls'):
                    mn=re.search(r'vlsseg(\d)',fn);nf=int(mn.group(1)) if mn else 1
                    # Expose the exact published load Require at a cut. Coq
                    # proves its arithmetic; QCP only matches identical terms.
                    off=4 if '+ 4' in a[1] else 0
                    base='PI+4*(bh*(IS/4)+bw)'
                    addr=f'({base}+{4*off})'
                    last='rv_stride_last(vl,rv_decode_ustride(IS))'
                    width=f'rv_stride_width({nf},vl)'
                    bounds=f' && 0<=vl && vl<={N} && PI<={addr} && {addr}+{width}<=PI+4*{neon.NI} && PI<={addr}+{last} && {addr}+{last}+{width}<=PI+4*{neon.NI}'
                    chunks[-1]=cut(pure()+f' && i_ptr=={base}'+bounds,heap(cur,[*regs(),f'UIntArray::undef_full({target}.s,{types[target]})']),tails)+m.group()
                    count+=1;tails[count]=nf
                    off=4 if '+ 4' in a[1] else 0
                    vec[target]=f'rv_ustrided_tuple({nf},{N},vl,4*(bh*(IS/4)+bw)+{4*off},IS,IN,T{count})'
                    chunks[-1]=chunks[-1][:-1]+f' /*@ where b=PI,n={neon.NI},L=IN */;'
                elif fn.startswith('qcp_p_vget_'):
                    vec[target]=f'rv_vget_list({N},{a[2]},{vec[a[1].lstrip("&")]})'
                else:raise ValueError(fn)
            pos=m.end()
        chunks.append(line[pos:]);result.append(''.join(chunks))
        if (mode=='body' and line=='    }\n') or (mode=='tail' and line.strip()=='break;'):
            mode='';vec={};types={};tails={}
    annotated=sig+contract+''.join(result)
    strip=lambda s:re.findall(r'\w+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
    assert strip(src)==strip(annotated),'annotation changed C tokens'
    head=f'#include "{LIB}/rvv/rvv_contracts_vlen{vlen}.h"\n#include "{LIB}/rvv/rvv_ustride_aliases.h"\n'
    head+=neon.decls()+f'/*@ Import Coq Require Import XtRvv.RvvProfile{vlen} */\n'
    head+='/*@ include strategies "arrays.strategies" */\n'
    head+='/*@ Extern Coq (xt_rstrides : Z -> Z -> Z -> Z -> Prop) (xt_rptr : Z -> Z -> Z -> Z -> Z -> Z -> Prop) (xt_rcursor : Z -> Z -> Z -> Z -> Z -> Z -> Prop) */\n'
    head+='/*@ Extern Coq (xt_rdomain : Z -> Z -> Z -> Z -> Z -> Z -> Z -> (Z -> Z) -> list Z -> list (option Z) -> Prop) */\n'
    head+='/*@ Extern Coq (xt_rpart : list Z -> list (option Z) -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list (option Z)) */\n'
    head+='#define assert(c) qcp_assert(c)\n#define XNN_UNREACHABLE qcp_assert(0)\n'
    Path(out).write_text(head+annotated)
    prof=Path(out).parent/f'RvvProfile{vlen}.v'
    text='From Coq Require Import ZArith String.\nFrom XtRvv Require Export RvvState.\nImport Snaive_C_Rules64.\nLocal Open Scope string_scope.\nLocal Open Scope sac.\n'
    for nf in (1,2,3,4):
        ty='vuint32m2'+(f'x{nf}' if nf>1 else '')+'_t'
        text+=f'Definition UndefStructPred{ty} (p:Z) : Assertion := UIntArray.undef_full &(p # "{ty}" ->ₛ "s") {N*nf}.\n'
    prof.write_text(text)

if __name__=='__main__':generate(int(sys.argv[1]),Path(sys.argv[2]))
