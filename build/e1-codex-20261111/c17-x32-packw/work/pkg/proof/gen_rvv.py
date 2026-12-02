#!/usr/bin/env python3
"""Attach the full reference postcondition and loop invariants to the exact
tool output.  Only comments are inserted; C tokens must remain identical.
QCP input uses the published bodyless intrinsic declarations, never host bodies.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

PKG = Path(__file__).resolve().parents[1]
ROOT = Path('/srv/home/yuechunsun/tools/lean')
LIB = ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6.6'


def tokens(text):
    text = re.sub(r'/\*.*?\*/|//[^\n]*', '', text, flags=re.S)
    return re.findall(r'[A-Za-z_]\w*|0[xX][\da-fA-F]+|\d+|==|!=|<=|>=|->|\+\+|--|\+=|-=|&&|\|\||[^\s]', text)


def join_pair_exits(source):
    """Retain the complete loop state at for/if joins; comments only."""
    inserts=[]
    pattern=r'for\s*\(\s*;\s*n\s*>=\s*2\s*;\s*n\s*-=\s*2\s*\)\s*\{'
    for m in re.finditer(pattern,source):
        start=source.rfind('/*@ Inv',0,m.start())
        assert start>=0
        end=source.index('*/',start)+2
        assert end<=m.start()
        invariant=source[start:end]
        assert 'exists ZM1 ZM2,' in invariant
        assertion=invariant.replace('/*@ Inv','/*@ Assert',1).replace('exists ZM1 ZM2,','exists ZM1 ZM2, n<2 &&',1)
        depth=0;finish=None
        for t in re.finditer(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|[{}]',source[m.end()-1:],re.S):
            if t[0]=='{':depth+=1
            elif t[0]=='}':
                depth-=1
                if depth==0:
                    finish=m.end()-1+t.end();break
        assert finish is not None
        inserts.append((finish,'\n'+assertion+'\n'))
    assert len(inserts)==2
    for pos,annotation in reversed(inserts):source=source[:pos]+annotation+source[pos:]
    return source


def generate(vlen, out, strategy_dir=None, source_file=None):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    selected = Path(source_file) if source_file is not None else PKG/'proof/lowered-fixed/x32-packw-gemm-goi.Bopt_fixed-rvv.lowered.c'
    original = selected.read_text()
    source = original
    n1, n2 = vlen//32, vlen//16
    contract = f'''/*@ With (F:PWMap) (W:list Z) (G:PWCall) (O:PWOutput)
                     (vf1:Z -> Z) (vf2:Z -> Z)
 Require g>0 && nc>0 && kc>0 && weights>0 && packed_weights>0 &&
   g == pw_groups(G) && nc == pw_channels(G) && kc == pw_depth(G) &&
   nr == 2 && kr == 1 && sr == 1 && extra_bytes == pw_extra_bytes(G) &&
   weights == pw_weights(G) && bias == pw_bias(G) && packed_weights == pw_output_base(G) &&
   pw_program_storage(F,W,G) && pw_map_nodup(F) && vsl_ok({n1},vf1) && vsl_ok({n2},vf2) &&
   pw_data(F) * pw_output(W,O)
 Ensure pw_data(F) * pw_output(W,pw_program(F,G,O)) */'''
    first = source.index('\n{', source.index('void test_rvv('))
    source = source[:first]+'\n'+contract+source[first:]
    # Merge the two clamp paths before declaring vector locals. All 13 live
    # C parameters/locals are retained; no C tokens or input domain change.
    initial = contract.split(' Require ',1)[1].split(' Ensure ',1)[0].strip()
    initial = initial.removesuffix('*/').strip()
    join_assert = '/*@ Assert c17_initial_params(G,g@pre,nc@pre,kc@pre,nr@pre,kr@pre,sr@pre,extra_bytes@pre,weights@pre,bias@pre,packed_weights@pre) && scale==scale@pre && params==params@pre && vl2==2 && '+initial+' */'
    clamp = 'if (vl2 < 2) vl2 = 2;'
    assert source.count(clamp)==1
    source = source.replace(clamp,clamp+'\n'+join_assert)
    source = source.replace('__riscv_vsetvl_e32m1(2);', '__riscv_vsetvl_e32m1(2) /*@ where vf=vf1 */;')
    source = source.replace('__riscv_vsetvl_e32m2(k);', '__riscv_vsetvl_e32m2(k) /*@ where vf=vf2 */;')
    def load_where(m):
        base = 'bias_ptr' if m[1]=='1' else m[3]
        count = 'n' if m[1]=='1' else 'k'
        return m[0][:-1]+f' /*@ where b={base}, n={count}, L=c17_input_values(F,{base},{count}) */;'
    source = re.sub(r'qcp_p_vle32_v_u32m([12])\(&(\w+), (\w+(?: \+ \d+)?), (\w+)\);', load_where, source)
    source = re.sub(r'(qcp_p_vsse32_v_u32m2\([^;]+\));', r'\1 /*@ where(sparse) */;', source)
    # Loop entry state has identical live register names on both bias paths.
    group = '(pw_groups(G)-g)'
    tile = '((nc-n)/2)'
    depth = '(kc-k)'
    common = f'''c17_initial_params(G,g@pre,nc@pre,kc@pre,nr@pre,kr@pre,sr@pre,extra_bytes@pre,weights@pre,bias@pre,packed_weights@pre) &&
      scale==scale@pre && params==params@pre &&
      nc>0 && kc>0 && nc==pw_channels(G) && kc==pw_depth(G) && nr==2 && kr==1 && sr==1 &&
      bias==pw_bias(G) && extra_bytes==pw_extra_bytes(G) &&
      pw_program_storage(F,W,G) && pw_map_nodup(F) && NoDup(W) && vsl_ok({n1},vf1) && vsl_ok({n2},vf2) &&
      vl2==2 && vl_max2=={n2} && pair_stride_bytes==pw_tile_bytes(G) &&
      0<=g && g<=pw_groups(G)'''
    regs = f'''UIntArray::full(vzero_m2.s,{n2},ZM2) *
      UIntArray::full(vzero_m1.s,{n1},ZM1)'''
    zprops = f'Zlength(ZM2)=={n2} && Zlength(ZM1)=={n1} && Znth(0,ZM1,0)==0 && Znth(1,ZM1,0)==0'
    bias_path = None
    lines = source.splitlines(True)
    result = []
    stage = None
    loop_count = 0
    do_inv = None
    for line in lines:
        if 'if XNN_LIKELY(bias != NULL)' in line:
            bias_path = True
        if '// Bias is NULL loop variant' in line:
            bias_path = False
        stripped = line.strip()
        if stripped.startswith('} while (g != 0);'):
            assert do_inv is not None
            result.append(line.replace('} while', '} '+do_inv+' while', 1))
            do_inv = None
            continue
        if stripped.startswith('for (; n >= 4;'):
            stage = 'four'
        elif stripped.startswith('for (; n >= 2;'):
            stage = 'pair'
        elif '// Handle single channel remainder' in line or 'if XNN_UNLIKELY(n != 0)' in line:
            stage = 'odd'
        if stripped == 'do {' or stripped.startswith('for (; n >=') or stripped == 'while (k > 0) {':
            assert bias_path is not None
            bp = f'bias_ptr==pw_bias_at(G,{group},0)' if stripped=='do {' else f'bias_ptr==pw_bias_at(G,{group},nc-n)'
            biasrel = bp+' && bias!=0' if bias_path else 'bias==0'
            geometry = f'weights==pw_group_weight(G,{group})'
            if stripped == 'do {':
                geometry += f' && packed_weights==pw_tile_output(G,{group},0)'
            state = f'pw_group_state(F,G,O,{group})'
            if stripped != 'do {':
                geometry += f''' && 0<g && 0<=n && n<=nc && (nc-n)%2==0 &&
                  w0==pw_tile_weight(G,{group},{tile}) &&
                  packed_weights==pw_tile_output(G,{group},{tile})'''
                state = f'pw_tile_state(F,G,O,{group},{tile})'
                geometry += ' && pw_window(F,w0,n*kc)'
                if bias_path:
                    geometry += ' && pw_window(F,bias_ptr,n)'
                geometry += ' && c17_store_cap(W,packed_weights,n,1,2)'
                if stage=='four':
                    geometry += ' && c17_store_cap(W,unsigned_last_nbits(unsigned_last_nbits(packed_weights,64)+pair_stride_bytes,64),n,4,2)'
            if stripped == 'while (k > 0) {':
                geometry = f'''0<g && weights==pw_group_weight(G,{group}) && 0<=k && k<=kc &&
                  0<=n && n<=nc && (nc-n)%2==0 &&
                  w0==pw_tile_weight(G,{group},{tile})+4*{depth} &&
                  packed_weights==pw_tile_output(G,{group},{tile})'''
                if stage == 'four':
                    geometry += f''' && n>=4 &&
                      w1==pw_tile_weight(G,{group},{tile})+4*kc+4*{depth} &&
                      w2==pw_tile_weight(G,{group},{tile})+8*kc+4*{depth} &&
                      w3==pw_tile_weight(G,{group},{tile})+12*kc+4*{depth} &&
                      p0==pw_tile_output(G,{group},{tile}) &&
                      p1==pw_tile_output(G,{group},{tile}+1) &&
                      p0w==p0+2+2*{depth} && p1w==p1+2+2*{depth}'''
                    geometry += ' && pw_window(F,w0,k) && pw_window(F,w1,k) && pw_window(F,w2,k) && pw_window(F,w3,k)'
                    geometry += ' && c17_store_cap(W,p0w,k,0,2*k) && c17_store_cap(W,p1w,k,0,2*k)'
                    if bias_path:
                        biasrel = f'bias!=0 && bias_ptr==pw_bias_at(G,{group},nc-n+4)'
                elif stage == 'pair':
                    geometry += f''' && n>=2 &&
                      w1==pw_tile_weight(G,{group},{tile})+4*kc+4*{depth} &&
                      p0==pw_tile_output(G,{group},{tile}) && p0w==p0+2+2*{depth}'''
                    geometry += ' && pw_window(F,w0,k) && pw_window(F,w1,k)'
                    geometry += ' && c17_store_cap(W,p0w,k,0,2*k)'
                    if bias_path:
                        biasrel = f'bias!=0 && bias_ptr==pw_bias_at(G,{group},nc-n+2)'
                else:
                    geometry += f''' && n==1 &&
                      p0==pw_tile_output(G,{group},{tile}) && p0w==p0+2+2*{depth}'''
                    geometry += ' && pw_window(F,w0,k)'
                    geometry += ' && c17_store_cap(W,p0w,k,0,2*k)'
                    if bias_path:
                        biasrel = f'bias!=0 && bias_ptr==pw_bias_at(G,{group},nc-n+1)'
                state = f'c17_{stage}_progress(F,G,O,{group},{tile},{depth})'
            more_vars = ''
            more_regs = ''
            if stripped == 'while (k > 0) {' and bias_path:
                more_vars = ' B01'
                more_regs = f' * UIntArray::full(b01.s,{n1},B01)'
                if stage == 'four':
                    more_vars += ' B23'
                    more_regs += f' * UIntArray::full(b23.s,{n1},B23)'
            pure=f'{common} && {zprops} && {biasrel} && {geometry}'
            inv = f'''/*@ Inv exists ZM1 ZM2{more_vars},
              {pure} &&
              {regs}{more_regs} * pw_data(F) * pw_output(W,{state}) */\n'''
            if stripped == 'do {':
                assert do_inv is None
                do_inv = inv
            else:
                result.append(inv)
            loop_count += 1
        result.append(line)
    assert loop_count == 12, loop_count
    assert do_inv is None
    source = join_pair_exits(''.join(result))
    assert tokens(original) == tokens(source), 'annotations changed C tokens'
    (out/'annotated.c').write_text(source)
    stubs = out/'include'; stubs.mkdir(exist_ok=True)
    for h in ('riscv_vector.h','stdint.h','stddef.h','qcp_rvv_ptr_ops.h'):
        (stubs/h).write_text('/* Proof frontend: declarations supplied by unified library. */\n')
    (stubs/'assert.h').write_text('#define assert(x) qcp_assert(x)\n')
    defs = '''typedef unsigned long long uintptr_t;
#define NULL ((void*)0)
#define XNN_LIKELY(x) (x)
#define XNN_UNLIKELY(x) (x)
/*@ Import Coq Require Import C17Packw.RvvProgress */
/*@ Extern Coq (PWMap :: *) (PWOutput :: *) (PWCall :: *) */
/*@ Extern Coq (pw_data: PWMap -> Assertion) (pw_output: list Z -> PWOutput -> Assertion)
 (pw_map_nodup:PWMap->Prop) (pw_window:PWMap->Z->Z->Prop)
 (NoDup:{A}->list A->Prop) (pw_write_window:list Z->Z->Z->Prop)
 (unsigned_last_nbits:Z->Z->Z)
 (c17_input_values:PWMap->Z->Z->list Z) (c17_input_rest:PWMap->Z->Z->Assertion)
 (c17_output_rest:list Z->PWOutput->Z->Z->Assertion)
 (c17_output_write:PWOutput->Z->Z->list Z->PWOutput)
 (c17_store_cap:list Z->Z->Z->Z->Z->Prop)
 (pw_get:PWMap->Z->Z) (pw_data_rest:PWMap->Z->Assertion)
 (pw_output_rest:list Z->PWOutput->Z->Assertion)
 (pw_output_put:PWOutput->Z->Z->PWOutput)
 (pw_program_storage: PWMap -> list Z -> PWCall -> Prop)
 (pw_program: PWMap -> PWCall -> PWOutput -> PWOutput)
 (pw_groups:PWCall->Z) (pw_channels:PWCall->Z) (pw_depth:PWCall->Z)
 (pw_extra_bytes:PWCall->Z) (pw_weights:PWCall->Z) (pw_bias:PWCall->Z)
 (pw_output_base:PWCall->Z) (pw_tile_bytes:PWCall->Z)
 (pw_group_weight:PWCall->Z->Z) (pw_bias_at:PWCall->Z->Z->Z)
 (pw_tile_weight:PWCall->Z->Z->Z) (pw_tile_output:PWCall->Z->Z->Z)
 (pw_group_state:PWMap->PWCall->PWOutput->Z->PWOutput)
 (pw_tile_state:PWMap->PWCall->PWOutput->Z->Z->PWOutput)
 (c17_pair_progress:PWMap->PWCall->PWOutput->Z->Z->Z->PWOutput)
 (c17_odd_progress:PWMap->PWCall->PWOutput->Z->Z->Z->PWOutput)
 (c17_four_progress:PWMap->PWCall->PWOutput->Z->Z->Z->PWOutput) */
'''
    defs += '/*@ Import Coq Require Import C17Packw.SparseOutputLoan */\n/*@ Extern Coq (c17_sparse_rest:list Z->PWOutput->Z->Z->Assertion) (c17_sparse_write:PWOutput->Z->Z->list Z->PWOutput) */\n'
    defs += '/*@ Import Coq Require Import C17Initial.InitialFacts */\n'
    defs += '/*@ Extern Coq (c17_initial_params:PWCall->'+'Z->'*10+'Prop) */\n'
    prelude = (LIB/f'rvv/rvv_contracts_vlen{vlen}.h').read_text()+'\n'+(LIB/f'rvv/rvv_sparse_contracts_vlen{vlen}.h').read_text()+'\n'+defs
    strategy_dir = Path(strategy_dir or PKG/'proof/strategies').resolve()
    prelude += '\n/*@ include strategies "'+str(strategy_dir/'packw.strategies')+'" */\n'
    (out/'prelude.h').write_text(prelude)
    cmd = ['gcc','-E','-P','-CC','-nostdinc','-I',str(stubs),'-include',str(out/'prelude.h'),str(out/'annotated.c'),'-o',str(out/'kernel.c')]
    r = subprocess.run(cmd,capture_output=True,text=True,timeout=60)
    if r.returncode: raise RuntimeError(r.stderr)
    flat = (out/'kernel.c').read_text()
    assert contract in flat, 'CPP lost the complete kernel contract'
    assert flat.count('/*@ Inv') == loop_count, 'CPP lost invariants'
    assert flat.count('/*@ Assert') == 3, 'CPP lost clamp/pair joins'
    clean = re.sub(r'/\*(?!@).*?\*/', '', flat, flags=re.S)
    clean = re.sub(r'//[^\n]*', '', clean)
    assert tokens(clean) == tokens(flat)
    (out/'kernel.c').write_text(clean)
    (out/'generation.json').write_text(json.dumps(dict(vlen=vlen,loops=loop_count,clamp_join_assertions=1,comments_only=True,cpp_argv=cmd),indent=2)+'\n')
    return out/'kernel.c'


if __name__ == '__main__':
    p=argparse.ArgumentParser(); p.add_argument('--vlen',type=int,choices=[128,256,512],required=True)
    p.add_argument('--out-dir',required=True)
    a=p.parse_args(); print(generate(a.vlen,a.out_dir))
