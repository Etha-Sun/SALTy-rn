import pathlib,re,sys
P=pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0,str(P/'proof/lib'))
from prepare_neon import tokens

def borrow(text):
 s=text;before=tokens(s);pos=s.index('void test_rvv(');head,body=s[:pos],s[pos:]
 head+='\n'+(P/'vendor/intrinsics-v1.6.6/neon/strategies/neon_array_def.h').read_text()
 head+='\n/*@ Import Coq Require Import C03Gemm.OutputState */'+(P/'proof/strategies/memory_array_def.h').read_text().split('/*@ Import Coq Require Import C03Gemm.OutputState */',1)[1]
 head+='\n/*@ Extern Coq (packed_except : Z -> Z -> Z -> list fp32 -> list Z -> Z -> Assertion) */\n/*@ include strategies "exact_array.strategies" */\n/*@ include strategies "neon_array.strategies" */\n'
 head+='\n/*@ Extern Coq (FloatArray::missing_i : Z -> Z -> Z -> Z -> list fp32 -> Assertion) (fp32_zero : fp32) */\n'
 N='nc@pre';K='(kc@pre/4)';BW='((uintptr_t)(w@pre))';heap=f'packed_heap({BW},{N},{K},W,M)';G=f'((({N}+7)/8)*({K}+1))';count=0
 def load(m):
  nonlocal count
  op,reg,ptr,vl=m.groups();panel=f'(({N}-nc)/8'+('+1)'if ptr.startswith('w1')else')');g=f'({panel}*({K}+1))'
  if not reg.startswith('vacc'):
   offset=int(re.search(r'\+\s*(\d+)',ptr)[1])//8 if '+' in ptr else 0
   g=f'({g}+1+(kc@pre-k)/4+{offset})'
  b=f'({BW}+32*{g})';n=f'Znth{{Z}}({g},M,0)';L=f'sublist{{fp32}}(8*{g},8*{g}+{n},W)';cell=f'FloatArray::full({b},{n},{L}) * FloatArray::undef_full({b}+4*{n},8-{n})';frame=f'packed_except({BW},{N},{K},W,M,{g})';bounds=f'0<={g} && {g}<{G} && (uintptr_t)({ptr})=={b}';count+=1
  return f'/*@ {bounds} && {heap} which implies {bounds} && {cell} * {frame} */\n'+f'{op}(&{reg}, {ptr}, {vl}) /*@ where b={b}, n={n}, L={L} */;'+f'\n/*@ {bounds} && {cell} * {frame} which implies {bounds} && {heap} */'
 body=re.sub(r'(qcp_p_vle32_v_f32m[24])\(&([A-Za-z0-9_]+), ([^,;]+), ([A-Za-z0-9_]+)\);',load,body)
 branch_sizes=[(m.start(),int(m[1]))for m in re.finditer(r'case\s+([1234])\s*:',re.sub(r'/\*.*?\*/',lambda m:' '*len(m[0]),body,flags=re.S))]
 scalar_sites=0;scalar_addresses=dict(dereference=0,subscript=0)
 def scalar(m):
  nonlocal scalar_sites
  # Preserve the C address form: *ak uses store(ak), while ak[j] uses store(ak+j).
  # QCP value lookup does not identify a raw pointer with pointer_offset(p, 0).
  line=m[0];indexed=re.findall(r'ak([0-3])\[([0-3])\]',line);direct=re.findall(r'\*ak([0-3])\b',line);reads=[(r,j,f'ak{r}+{j}')for r,j in indexed]+[(r,'0',f'ak{r}')for r in direct];scalar_addresses['subscript']+=len(indexed);scalar_addresses['dereference']+=len(direct);nr=next(n for pos,n in reversed(branch_sizes)if pos<m.start());rows=list(range(nr));base='((uintptr_t)(a@pre))';sa='a_stride@pre';inp=f'input_rows(mr@pre,{base},{sa},{K},A)';cells=' * '.join(f'FloatArray::full({base}+{r}*{sa},{K},Znth({r},A,nil))'for r in rows);scalar_sites+=1
  elements=[];bounds=[]
  for r,j,address in reads:
   idx=f'((kc@pre-k)/4+{j})';L=f'Znth({r},A,nil)';rb=f'({base}+{r}*{sa})';bounds.append(f'0<={idx} && {idx}<{K} && (uintptr_t)ak{r}=={rb}+4*((kc@pre-k)/4)');elements.append(f'store({address},float,Znth({idx},{L},fp32_zero)) * FloatArray::missing_i({rb},{idx},0,{K},{L})')
  for r in set(rows)-{int(r)for r,j,address in reads}:elements.append(f'FloatArray::full({base}+{r}*{sa},{K},Znth({r},A,nil))')
  pure=' && '.join(bounds);elems=' * '.join(elements)
  return f'/*@ mr@pre=={nr} && {inp} which implies mr@pre=={nr} && {cells} */\n'+f'/*@ {pure} && {cells} which implies {pure} && {elems} */\n'+line+f'\n/*@ {pure} && {elems} which implies {pure} && {cells} */\n'+f'/*@ mr@pre=={nr} && {cells} which implies mr@pre=={nr} && {inp} */'
 body=re.sub(r'float av[0-3](?:_[0-3])?\s*=[^;]*;|qcp_p_vfmacc_vf_f32m4\([^;]*\*ak[0-3][^;]*;',scalar,body)
 s=(head+body).replace('Znth{Z}(','Znth(').replace('sublist{fp32}(','sublist(');assert tokens(s)==before;assert count>0

 return s,dict(borrowed_load_sites=count,borrowed_scalar_statements=scalar_sites,scalar_address_forms=scalar_addresses,C_tokens_unchanged=True)
