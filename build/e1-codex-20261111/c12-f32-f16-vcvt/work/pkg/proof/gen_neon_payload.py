#!/usr/bin/env python3
"""Extract the four-lane store composition verbatim from an actual generated VC."""
import pathlib,re,argparse,hashlib,json
P=pathlib.Path(__file__).resolve().parents[1]
def generate(goal,out,width=4,raw=False):
 field='test_neon_entail_wit_'+('4' if width==4 else '2');s=pathlib.Path(goal).read_text();body=re.search(r'^Definition '+field+r' :=(.*?)(?=^Definition )',s,re.M|re.S).group(1).split('|--')[0];mark='UShortArray.full o '+str(width)+' ';start=body.index(mark)+len(mark);assert body[start]=='(';depth=0;end=None
 for i in range(start,len(body)):
  if body[i]=='(':depth+=1
  if body[i]==')':
   depth-=1
   if depth==0:end=i+1;break
 assert end is not None;expr=body[start:end];mapping={'R':'X','R_4':'V'} if width==4 else {'R':'X0','R_2':'X1','R_7':'V0','R_8':'V1'}
 assert set(re.findall(r'\bR(?:_\d+)?\b',expr))==set(mapping)
 for key,val in mapping.items():expr=re.sub(r'\b'+key+r'\b',val,expr)
 if raw:
  assert width==4 and expr.startswith('(n_vst1_u16 ') and expr.endswith(')')
  expr=expr[len('(n_vst1_u16 '):-1]
 text='''(* The exact four-lane output composition in test_neon_entail_wit_4. *)
From Coq Require Import ZArith List.
From NeonLib Require Import NeonLib.
Local Open Scope Z_scope.
Definition c12_actual_neon_pack (X V:list Z):list Z :=
'''+expr+'.\n'
 if raw:text=text.replace('c12_actual_neon_pack (X V:list Z)','c12_actual_neon_raw_pack (X V:list Z)')
 if width==8:text=text.replace('four-lane','eight-lane').replace('entail_wit_4','entail_wit_2').replace('c12_actual_neon_pack (X V:list Z)','c12_actual_neon_pack8 (X0 X1 V0 V1:list Z)')
 out=pathlib.Path(out);out.write_text(text)
 out.with_suffix('.provenance.json').write_text(json.dumps(dict(goal_sha256=hashlib.sha256(s.encode()).hexdigest(),field=field,composition_sha256=hashlib.sha256(text.encode()).hexdigest()),indent=2)+'\n')
 return text
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--goal',required=True);ap.add_argument('--out',required=True);ap.add_argument('--width',type=int,choices=[4,8],default=4);ap.add_argument('--raw',action='store_true');a=ap.parse_args();generate(a.goal,a.out,a.width,a.raw)
