#!/usr/bin/env python3
"""W27 refutation format: public claim and a same-body named-result caller.
Original kernel declarations are copied byte-for-byte from their proved units.
"""
import pathlib,json
P=pathlib.Path(__file__).resolve().parents[1]
contracts=json.loads((P/'contracts/model/kernel-contracts.json').read_text())
sig='''int equivalent(size_t channels, size_t output_width, const float** input,
 const float* weights, float* left, float* right, intptr_t input_stride,
 size_t output_increment, size_t input_offset, size_t input_pixel_stride,
 const float* zero, const struct xnn_f32_minmax_params* params)'''
args=['channels','output_width','input','weights','input_stride','output_increment','input_offset','input_pixel_stride','zero']
getters=['dw_channels','dw_width','dw_input','dw_weights','dw_input_stride','dw_out_increment','dw_offset','dw_pixel_stride','dw_zero_ptr']
ghosts='(DA:Geometry) (DB:Geometry) (F:DwROMap) (P:DwPtrMap) (WA:list Z) (WB:list Z) (OA:DwOutput) (OB:DwOutput) (lo:fp32) (hi:fp32) (vf:Z->Z)'
heap=lambda A,B:'dw_data(F) * dw_ptr_data(P) * dw_output(WA,'+A+') * dw_output(WB,'+B+')'
body='''{
 test_neon(channels,output_width,input,weights,left,input_stride,output_increment,input_offset,input_pixel_stride,zero,params)
 /*@ where D=DA,F=F,P=P,W=WA,O=OA,lo=lo,hi=hi */;
 test_rvv(channels,output_width,input,weights,right,input_stride,output_increment,input_offset,input_pixel_stride,zero,params)
 /*@ where D=DB,F=F,P=P,W=WB,O=OB,lo=lo,hi=hi,vf=vf */;
 return 1;
}
'''
prefix='''/* [VEKTO-C-018] Inputs/read-only memory and outputs are separated.
   The public universal observation claim is REFUTED by CallObservation.v.
   A same-body caller separately proves both original named-result contracts.
   No kernel C statement or public kernel Require is changed. */
typedef unsigned long long size_t;
typedef long long intptr_t;
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
#define XNN_OOB_READS
'''
prefix+='#include "'+str(P/'contracts/model/memory.h')+'"\n'
prefix+='/*@ Import Coq Require Import VektoRvv.RvvModel Dwconv.PairObservation */\n'
prefix+='/*@ Extern Coq (dw_pair_observed:Geometry->Geometry->DwOutput->DwOutput->Prop) */\n'
records={}
for isa,N in [('rvv128',16),('rvv256',32),('rvv512',64)]:
 req=['params!=0','channels>0','output_width>0']
 for D in ['DA','DB']:req += [x+'=='+g+'('+D+')'for x,g in zip(args,getters)]
 req+=['left==dw_out(DA)','right==dw_out(DB)','dw_valid(F,P,WA,DA)','dw_valid(F,P,WB,DB)','dw_distinct(WA)','dw_distinct(WB)',
 'dw_present(F,&(params->scalar.min))','dw_present(F,&(params->scalar.max))','dw_same(lo,dw_get(F,&(params->scalar.min)))','dw_same(hi,dw_get(F,&(params->scalar.max)))','vsl_ok('+str(N)+',vf)']
 require=' && '.join(req)+' && '+heap('OA','OB')
 claimed='exists (A:DwOutput) (B:DwOutput), __return==1 && dw_result_related(WA,DA,OA,dw_A_result(F,P,DA,lo,hi,OA),A) && dw_result_related(WB,DB,OB,dw_B_result(vf,F,P,DB,lo,hi,OB),B) && dw_pair_observed(DA,DB,A,B) && '+heap('A','B')
 named='exists (A:DwOutput) (B:DwOutput), __return==1 && dw_result_related(WA,DA,OA,dw_A_result(F,P,DA,lo,hi,OA),A) && dw_result_related(WB,DB,OB,dw_B_result(vf,F,P,DB,lo,hi,OB),B) && '+heap('A','B')
 start=prefix+contracts['neon']+contracts[isa]+sig+'\n/*@ With '+ghosts+'\n Require '+require+'\n Ensure '
 public=start+claimed+' */\n'+body
 unit=start+named+' */\n'+body
 target=P/'proof/pair'/isa;target.mkdir(parents=True,exist_ok=True)
 (target/'kernel.c').write_text(unit)
 (P/'spec'/('pair-'+isa+'.c')).write_text(public)
 records[isa]=dict(require=require,public_ensure=claimed,named_ensure=named,body=body,signature=sig)
 if isa=='rvv128':(P/'spec.c').write_text(public)
(P/'contracts/model/pair-contracts.json').write_text(json.dumps(records,indent=2)+'\n')
