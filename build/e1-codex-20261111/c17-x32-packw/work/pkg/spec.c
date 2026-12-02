/* Proof comparator for the approved repair. Callee contracts are extracted
 * from the actual source-proof units; neither kernel is implemented here. */
#include "kernel_contracts.h"
/*@ Import Coq Require Import X32Packw.ObservationFacts */
/*@ Extern Coq (pw_exact:PWOutput->Z->Z->Prop)
 (pw_observation:PWMap->PWCall->PWOutput->Z->Z->Prop)
 (In:{A}->A->list A->Prop) */
/*@ include strategies "observe.strategies" */
uint32_t pw_read_output(const uint32_t* p)
/*@ With (W:list Z) (O:PWOutput) (x:Z)
 Require p>0 && NoDup(W) && In(p,W) && pw_exact(O,p,x) && pw_output(W,O)
 Ensure __return==x && pw_output(W,O) */
{
 return *p;
}

/* Arbitrary initialized observed word, including initialized holes/gaps.
 * Full-map refinement is required of both callees independently. */
int test_equivalence(size_t g,size_t nc,size_t kc,size_t nr,size_t kr,size_t sr,
 const uint32_t*weights,const uint32_t*bias,const void*scale,
 uint32_t*packed_weights,size_t extra_bytes,const void*params,const uint32_t*address)
/*@ With (F:PWMap) (W:list Z) (G:PWCall) (O:PWOutput) (x:Z)
 (vf1:Z -> Z) (vf2:Z -> Z)
 Require g>0 && nc>0 && kc>0 && weights>0 && packed_weights>0 &&
 g==pw_groups(G) && nc==pw_channels(G) && kc==pw_depth(G) &&
 extra_bytes==pw_extra_bytes(G) && nr==2 && kr==1 && sr==1 &&
 pw_program_storage(F,W,G) && pw_map_nodup(F) &&
 weights==pw_weights(G) && bias==pw_bias(G) && packed_weights==pw_output_base(G) &&
 vsl_ok(PW_N1,vf1) && vsl_ok(PW_N2,vf2) &&
 address>0 && In(address,W) && pw_observation(F,G,O,address,x) &&
 pw_data(F) * pw_output(W,O)
 Ensure __return==1 && pw_data(F) * pw_output(W,pw_program(F,G,O)) */
{
 test_neon(g,nc,kc,nr,kr,sr,weights,bias,scale,packed_weights,extra_bytes,params) /*@ where F=F,W=W,G=G */;
 const uint32_t left=pw_read_output(address) /*@ where W=W,x=x */;
 test_rvv(g,nc,kc,nr,kr,sr,weights,bias,scale,packed_weights,extra_bytes,params) /*@ where F=F,W=W,G=G,vf1=vf1,vf2=vf2 */;
 const uint32_t right=pw_read_output(address) /*@ where W=W,x=x */;
 return left==right;
}
