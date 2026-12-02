#!/usr/bin/env python3
"""Only insert contracts and cut assertions into the v1.21 tool output.

The output observation preserves arbitrary option-valued padding. No intrinsic
contract is defined here: the published header is included verbatim.
"""
from pathlib import Path
import re
import sys

PKG=Path(__file__).resolve().parents[2]
LIB=PKG/'contracts/unified'
MAX='18446744073709551615'
PTRDIFF_MAX='9223372036854775807'
CC='((BW+1)/2-(block_width+1)/2)'
C=f'(2*{CC})'
R='(BH-bh)'
NI='xt_nin(BW,BH,IS)'
NO='xt_nout(BW,BH,OS)'
def ul(x):return f'unsigned_last_nbits({x},64)'
FP=(f'1<=BW && 1<=BH && 0<=IS && IS<={MAX} && 0<=OS && OS<={MAX} && '
    f'IS%4==0 && OS%4==0 && xt_strideok(BW,BH,OS)==1 && xt_strideok(BH,BW,IS)==1 && '
    f'4*{NI}<={PTRDIFF_MAX} && 0<=PI && 0<=PO && PI+4*{NI}<={MAX} && PO+4*{NO}<={MAX} && '
    f'Zlength(IN)=={NI} && Zlength(OLD)=={NO}')
K=('tile_height==2 && tile_width==2 && tile_hbytes==8 && tile_wbytes==8 && '
   'input==PI && output==PO && input_stride==IS && output_stride==OS && block_height==BH && '
   f'input_reset=={ul("8-xt_rd(BH,2)*IS")} && input_offset=={ul("2*IS")} && '
   f'output_reset=={ul("2*OS-xt_rd(BH,2)*4")}')
def part(c=C,r=R):return f'xt_mpart(IN,OLD,BW,BH,IS,OS,{c},{r})'
def spatial(cur,vec):
    return ' * '.join([f'UIntArray::full(PI,{NI},IN)',f'UIntArray::mixed_full(PO,{NO},{cur})',*vec])
def decls():
    return '''/*@ Import Coq Require Import XtRvv.NeonModel */
/*@ Extern Coq (UIntArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
 (xt_nin : Z -> Z -> Z -> Z) (xt_nout : Z -> Z -> Z -> Z)
 (xt_rd : Z -> Z -> Z) (xt_doz : Z -> Z -> Z) (xt_ispo2 : Z -> Z)
 (xt_strideok : Z -> Z -> Z -> Z) (xt_ok : Z -> Z -> Z -> Z)
 (xt_mpart : list Z -> list (option Z) -> Z -> Z -> Z -> Z -> Z -> Z -> list (option Z))
 (xt_result : list Z -> list (option Z) -> Z -> Z -> Z -> Z -> list (option Z))
 (xt_lane0 : list Z -> list Z)
 (xt_mput : list (option Z) -> Z -> list Z -> list (option Z)) */
'''

def main():
    out=Path(sys.argv[1]);out.parent.mkdir(parents=True,exist_ok=True)
    source=Path(sys.argv[2]) if len(sys.argv)>2 else PKG/'proof/lowered/neon/x32-transposec.A-neon.normalized.c'
    src=source.read_text()
    sig,body=src.split('{',1);body='{'+body
    # [VEKTO-C-031]/[VEKTO-C-024]: this array window belongs to one C input
    # object, whose span and one-past address are representable.
    contract=('/* [VEKTO-C-031] The entire input window is in one C object.\n'
              ' * [VEKTO-C-024] Its one-past address is representable without wrap. */\n'
              '/*@ With (BW : Z) (BH : Z) (IS : Z) (OS : Z) (PI : Z) (PO : Z) '
              '(IN : list Z) (OLD : list (option Z))\n Require '+FP+
              ' && block_width==BW && block_height==BH && input_stride==IS && output_stride==OS && input==PI && output==PO && '+spatial('OLD',[])+
              '\n Ensure '+spatial('xt_result(IN,OLD,BW,BH,IS,OS)',[])+' */\n')
    # These scalar helpers are the same bodies as the W26 parse shim/XNN math;
    # they remain real functions with their own generated obligations.
    rvv=(LIB/'rvv/rvv_contracts_vlen128.h').read_text()
    assert_decl=re.search(r'void qcp_assert\(int c\).*?;',rvv,re.S).group()
    prelude=assert_decl+'\n'+'''typedef unsigned long long uintptr_t;
#define assert(x) qcp_assert(x)
#define XNN_OOB_READS
#define XNN_UNPREDICTABLE(x) (!!(x))
static inline size_t doz(size_t a, size_t b)
/*@ Require emp Ensure __return==xt_doz(a@pre,b@pre) */
{ return XNN_UNPREDICTABLE(b<a) ? a-b : 0; }
static inline _Bool is_po2(size_t n)
/*@ Require emp Ensure __return==xt_ispo2(n@pre) */
{ return (n!=0) && ((n & (n-1))==0); }
static inline size_t round_down_po2(size_t n, size_t q)
/*@ Require q==2 && emp Ensure __return==xt_rd(n@pre,q@pre) */
{ assert(is_po2(q)); return n & -q; }
'''
    def cut(pure,heap):return '/*@ Assert '+pure+' && '+heap+' */\n'
    def pure(stage='inv',adv=None):
        a=adv or dict(i0=0,i1=0,o0=0,o1=0)
        p=(FP+' && '+K+f' && 0<block_width && block_width<=BW && block_width*(BW-block_width-{C})==0 && '
           '0<=bh && bh<=BH && bh%2==BH%2 && ')
        p+=f'i0=={ul(f"PI+8*{CC}+({R}+2*{a[chr(105)+chr(48)]})*IS")} && '
        p+=f'i1=={ul(f"PI+8*{CC}+({R}+1+2*{a[chr(105)+chr(49)]})*IS")} && '
        p+=f'o0=={ul(f"PO+{C}*OS+4*{R}+8*{a[chr(111)+chr(48)]}")} && '
        p+=f'o1=={ul(f"PO+{C}*OS+4*{R}+xt_ok(1,block_width,OS)+8*{a[chr(111)+chr(49)]}")}'
        if stage=='row': p+=' && 2<=bh'
        if stage=='tail': p+=' && bh==1 && PO%4==0'
        return p
    rowinv=pure()+' && '+spatial(part(),[])
    # Post-tested outer invariant describes the next tile, exactly as W26.
    outer=(FP+' && '+K+f' && 0<=block_width && 1<={CC} && 2*({CC}-1)<BW && block_width+{C}>=BW && '
           f'block_width*(BW-block_width-{C})==0 && '
           f'i0=={ul(f"PI+8*{CC}")} && i1=={ul(f"PI+8*{CC}+IS")} && '
           f'o0=={ul(f"PO+{C}*OS")} && o1=={ul(f"PO+{C}*OS+xt_ok(1,BW-2*({CC}-1),OS)")} && '+spatial(part(C,'0'),[]))
    body=body.replace('  assert(block_width', '  '+cut(FP+' && (BW==1 || 4*BH<=OS) && (BH==1 || 4*BW<=IS) && block_width==BW && block_height==BH && input_stride==IS && output_stride==OS && input==PI && output==PO',spatial('OLD',[]))+'  assert(block_width',1)
    body=body.replace('    for (; bh >= 2; bh -= 2) {','    /*@ Inv '+rowinv+' */\n    for (; bh >= 2; bh -= 2) {')
    body=body.replace('  } while (block_width != 0);','  }\n  /*@ Inv '+outer+' */\n  while (block_width != 0);')
    # Insert cuts only at stores; all live vector lists are deterministic.
    lines=body.splitlines(keepends=True);result=[]
    vec={};types={};adv=dict(i0=0,i1=0,o0=0,o1=0);cur=part();mode=''
    for line in lines:
        if 'for (; bh >= 2;' in line:
            mode='row';vec={};types={};adv=dict(i0=0,i1=0,o0=0,o1=0);cur=part()
        if 'if (bh != 0)' in line:
            mode='tail';vec={};types={};adv=dict(i0=0,i1=0,o0=0,o1=0);cur=part()
        if not mode:
            result.append(line);continue
        if '    i0 = (const uint32_t*)' in line:
            result.append(cut(FP+' && '+K+f' && 0<block_width && block_width<=BW && block_width*(BW-block_width-{C})==0 && bh==BH%2 && '
                f'i0=={ul(f"PI+8*{CC}+xt_rd(BH,2)*IS")} && i1=={ul(f"PI+8*{CC}+(xt_rd(BH,2)+1)*IS")} && '
                f'o0=={ul(f"PO+{C}*OS+4*xt_rd(BH,2)")} && o1=={ul(f"PO+{C}*OS+4*xt_rd(BH,2)+xt_ok(1,block_width,OS)")}',spatial(part(f'({C}+2)','0'),[])))
            mode='';result.append(line);continue
        # At the closing brace of the row loop, block-scoped vectors disappear.
        if line=='    }\n' and mode=='row':
            vec={};types={};result.append(line);continue
        for typ,name in re.findall(r'\b(uint32x2(?:x2)?_t)\s+(\w+)\s*;',line):types[name]=4 if 'x2x2' in typ else 2
        pattern=r'((?:qcpo_\w+|qcp_copy_uint32x2_t))\(([^;]+?)\);'
        pos=0;chunks=[]
        for m in re.finditer(pattern,line):
            chunks.append(line[pos:m.start()]);fn=m.group(1);args=[x.strip() for x in m.group(2).split(',')]
            if fn in ('qcpo_vst1_u32','qcpo_vst1_lane_u32'):
                dest=args[0];v=args[1].lstrip('&');small=fn.endswith('lane_u32');n=1 if small else 2
                idx=f'({C}*(OS/4)+{R}'+('+xt_ok(1,block_width,OS)/4' if dest=='o1' else '')+')'
                regs=[f'UIntArray::full({vname}.s,{types[vname]},{val})' for vname,val in vec.items()]
                before=[f'UIntArray::full(PI,{NI},IN)',*regs,
                        f'UIntArray::mixed_full(PO,{idx},sublist(0,{idx},{cur}))',
                        (f'UCharArray::undef_full({dest},4)' if small else f'UIntArray::undef_full({dest},2)'),
                        f'UIntArray::mixed_full(pointer_offset({dest},{n},unsigned int),{NO}-{idx}-{n},sublist({idx}+{n},{NO},{cur}))']
                chunks.append(cut(pure(stage=mode,adv=adv)+' && 0<='+idx+' && '+idx+'+'+str(n)+'<='+NO,' * '.join(before)))
                chunks.append(m.group())
                val=f'xt_lane0({vec[v]})' if small else f'n_vst1_u32({vec[v]})'
                cur=f'xt_mput({cur},{idx},{val})'
                chunks.append(cut(pure(stage=mode,adv=adv),spatial(cur,regs)))
            else:
                chunks.append(m.group())
                target=args[0].lstrip('&')
                if fn=='qcpo_vld1_u32':
                    rowextra='0' if args[1]=='i0' else '1'
                    idx=f'({C}+({R}+{rowextra})*(IS/4))'
                    vec[target]=f'n_vld1_u32(win_get({idx},2,IN))'
                    # Explicit base/index instantiation of the canonical load contract.
                    chunks[-1]=m.group()[:-1]+f' /*@ where base=PI, n={NI}, idx={idx} */;'
                elif fn=='qcpo_vmov_n_u32':vec[target]=f'n_vmov_n_u32({args[1]})'
                elif fn=='qcpo_vzip_u32':vec[target]=f'n_vzip_u32({vec[args[1].lstrip("&")]},{vec[args[2].lstrip("&")]})'
                elif fn=='qcpo_tuple_get_uint32x2x2_t':vec[target]=f'n_tuple_get_uint32x2x2_t({vec[args[1].lstrip("&")]},{args[2]})'
                elif fn=='qcp_copy_uint32x2_t':vec[target]=vec[args[1].lstrip('&')]
                else:raise ValueError(fn)
            pos=m.end()
        chunks.append(line[pos:]);result.append(''.join(chunks))
        for v in ('i0','i1','o0','o1'):
            if re.search(r'\b'+v+r'\s*=\s*\(uint32_t\*\)',line):adv[v]+=1
    annotated=sig+contract+''.join(result)
    def tokens(s):return re.findall(r'\w+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
    assert tokens(src)==tokens(annotated),'annotation changed C tokens'
    head=f'#include "{LIB}/neon/neon_contracts.h"\n'+decls()+prelude
    out.write_text(head+annotated)
    print(out)

if __name__=='__main__':main()
