"""Canonical strong kernel contracts, shared by body units and public caller.
Verification is incomplete until the body VC_Correct modules and their complete
call closure are linked. No result equality is assumed in the Require.
"""
from pathlib import Path

ARGS = 'size_t output_pixels, size_t kernel_elements, size_t channels, const float **input, size_t input_offset, size_t input_pixel_stride, float *output, size_t input_increment, size_t output_increment, const struct xnn_f32_minmax_params *params'
WITH = 'With (F:MPFloatMap) (U:list Z) (PT:MPPtrMap) (W:list Z) (old:MPOutput) (lo:fp32) (hi:fp32)'
NAMES = ['output_pixels','kernel_elements','channels','input_offset','input_pixel_stride','input_increment','output_increment','input','output','params']
GEO = 'output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,output,output_increment'
PURE = ' && '.join(['0<output_pixels','0<channels','params!=0',
    *('mp_word64('+n+')' for n in NAMES),
    'mp_geometry_any(F,U,PT,W,'+GEO+')',
    'mp_c031_geometry(PT,'+GEO+')',
    'mp_params_present(F,&(params->scalar.min),&(params->scalar.max),lo,hi)'])
HEAP = 'mp_input_mem(F,U,PT) * mp_out(W,old)'
COMPLETE = 'mp_complete(F,PT,old,output_pixels@pre,kernel_elements@pre,channels@pre,input@pre,input_offset@pre,input_pixel_stride@pre,input_increment@pre,output@pre,output_increment@pre,lo,hi)'
POST = 'mp_input_mem(F,U,PT) * mp_out(W,'+COMPLETE+')'
CONTRACT = '/*@ '+WITH+'\n Require '+PURE+' && '+HEAP+'\n Ensure '+POST+' */'
PRELUDE = '''/* [VEKTO-C-018] input/output disjoint ownership.
 * [VEKTO-C-031] both C calls defined; same-object pointer arithmetic is
 * a caller condition, its flat-address consequences are in mp_c031_geometry.
 * Unwritten output/padding remains arbitrary (unified rulings 25/26).
 * Exact binary32 values and the original unwritten frame are observed.
 * All ordinary callee bodies still require independent proofs and closure. */
typedef unsigned long long size_t;
typedef unsigned long long uintptr_t;
typedef long long ptrdiff_t;
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
#define XNN_OOB_READS
/*@ Import Coq Require Import MaxPool.C031 MaxPool.C017 */
/*@ Extern Coq (MPFloatMap :: *) (MPPtrMap :: *) (MPOutput :: *) */
/*@ Extern Coq
 (mp_c017:MPFloatMap->MPPtrMap->Z->Z->Z->Z->Z->Z->Z->fp32->fp32->Prop)
 (mp_word64:Z->Prop)
 (mp_geometry_any:MPFloatMap->list Z->MPPtrMap->list Z->Z->Z->Z->Z->Z->Z->Z->Z->Z->Prop)
 (mp_c031_geometry:MPPtrMap->Z->Z->Z->Z->Z->Z->Z->Z->Z->Prop)
 (mp_params_present:MPFloatMap->Z->Z->fp32->fp32->Prop)
 (mp_input_mem:MPFloatMap->list Z->MPPtrMap->Assertion)
 (mp_out:list Z->MPOutput->Assertion)
 (mp_complete:MPFloatMap->MPPtrMap->MPOutput->Z->Z->Z->Z->Z->Z->Z->Z->Z->fp32->fp32->MPOutput) */
'''

C017 = 'mp_c017(F,PT,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,lo,hi)'

def rvv_contract(vlen=128):
    assert vlen in (128,256,512)
    return CONTRACT.replace(WITH,WITH+' (vf:Z -> Z)').replace('Require '+PURE,'Require vsl_ok('+str(vlen//4)+',vf) && '+PURE+' && '+C017)

def header(vlen=128):
    return PRELUDE+'\n/*@ Import Coq Require Import VektoRvv.RvvModel */\n/*@ Extern Coq (vsl_ok:Z->(Z->Z)->Prop) */\n'+\
        'void test_neon('+ARGS+')\n'+CONTRACT+';\n'+\
        'void test_rvv('+ARGS+')\n'+rvv_contract(vlen)+';\n'


def caller(vlen=128):
    args='output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,output,input_increment,output_increment,params'
    complete=COMPLETE.replace('@pre','')
    return '''/* Public sequential replay specification. Both strong kernel body proofs
 * are mandatory before this caller can be considered closed. Return 1 is a
 * proof witness; the Ensure retains the full exact output-map obligation. */
#include "proof/bridge/kernel_contract.h"
/*@ Import Coq Require Import MaxPool.ProgramEq */
int equivalent('''+ARGS+')\n/*@ '+WITH+' (vf:Z -> Z)\n Require vsl_ok('+str(vlen//4)+',vf) && '+PURE+' && '+C017+' && '+HEAP+'\n Ensure __return==1 && '+POST+''' */
{
  test_neon('''+args+''') /*@ where F=F,U=U,PT=PT,W=W,old=old,lo=lo,hi=hi */;
  test_rvv('''+args+') /*@ where F=F,U=U,PT=PT,W=W,old='+complete+''',lo=lo,hi=hi,vf=vf */;
  return 1;
}
'''
