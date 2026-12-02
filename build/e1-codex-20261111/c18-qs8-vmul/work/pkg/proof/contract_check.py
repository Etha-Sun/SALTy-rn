"""Compare the four generated body contracts with the public bridge target."""
import pathlib,re,json,hashlib
P=pathlib.Path(__file__).resolve().parents[1]
def toks(s):return re.findall(r'\w+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*',' ',s,flags=re.S))
def declaration(s,name):
 s=s[s.index('void '+name+'('):];a=s.index('/*@');b=s.index('*/',a)+2
 return s[:a].strip(),s[a:b]
def one(unit,arch,vlen=None):
 name='test_'+arch;bridge=(P/'proof/bridge/bridge.h').read_text();sig,target=declaration(bridge,name)
 if vlen:target=target.replace('C18_VLMAX',str(vlen//4))
 text=pathlib.Path(unit).read_text();actual_sig,actual=declaration(text,name)
 low=P/('proof/lowered/neon/neon-unit-v16b.normalized.c' if arch=='neon' else 'proof/lowered/rvv/qs8-vmul-minmax-fp32.Bopt-rvv.lowered.c')
 original=low.read_text();original=original[original.index('void '+name+'('):]
 generated=text[text.index('void '+name+'('):]
 def validate(candidate):
  candidate_sig,contract=declaration(candidate,name)
  assert contract==target,'kernel/bridge contract bytes differ'
  assert toks(sig)==toks(candidate_sig),'kernel/bridge signature tokens differ'
  assert toks(original)==toks(candidate),'kernel C tokens changed'
 validate(generated)
 bads=[generated.replace('batch+7','batch+6',1),generated.replace('rd_mem(M)','rd_mem(M) * rd_mem(M)',1),generated.replace('qs8_'+arch+'_list','qs8_'+arch+'_list_MUTANT',1),generated.replace('batch','batch_MUTANT',1)]
 for bad in bads:
  assert bad!=generated
  try:validate(bad)
  except AssertionError:pass
  else:raise AssertionError('negative mutation accepted')
 return {'side':arch,'vlen':vlen,'contract_bytes':len(actual),'contract_sha256':hashlib.sha256(actual.encode()).hexdigest(),'negative_mutations_rejected':4,'ordinary_C_tokens_unchanged':True}
def run(out,profiles):
 out=pathlib.Path(out);out.mkdir(parents=True,exist_ok=True)
 results=[one(profiles['neon'],'neon')]+[one(profiles[str(v)],'rvv',v) for v in [128,256,512]]
 (out/'status.json').write_text(json.dumps({'passed':True,'results':results},indent=2));return results
if __name__=='__main__':
 import sys
 print(run(sys.argv[1],json.loads(pathlib.Path(sys.argv[2]).read_text())))
