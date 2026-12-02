import re
KEYWORDS={"if","while","for","return","sizeof","switch","do","else"}
def function_defs(text):
    """{name: (signature+contract text, body text)} of every function *defined* in preprocessed C text."""
    result = {}
    for match in re.finditer(r'(?m)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', text, re.S):
        name = match.group(1)
        position = match.end()
        depth = 1
        while depth:
            depth += (text[position] == '{') - (text[position] == '}')
            position += 1
        result[name] = (text[match.start():match.end() - 1], text[match.end():position - 1])
    return result


def callees(body):
    code = re.sub(r'/\*.*?\*/|//[^\n]*', '', body, flags=re.S)
    return {n for n in re.findall(r'\b([A-Za-z_]\w*)\s*\(', code) if n not in KEYWORDS}


def proved_functions(goal_text):
    """Functions with a body that has verification conditions in this goal file (witness names `<fn>_<kind>_wit_<n>`)."""
    return set(re.findall(r'(?m)^Definition (\w+?)_(?:safety|return|entail|partial_solve)_wit_\d+(?:_pure|_aux)? ', goal_text))


def code_tokens(text):
 return re.findall(r'[A-Za-z_]\w*|\d+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*','',text,flags=re.S))

def check_closure(pkg,run,library,vlen):
 pkg,run,library=map(__import__('pathlib').Path,(pkg,run,library))
 units=[(run/f'public-{vlen}/public.c',run/f'public-{vlen}/qcp/public_goal.v',run/f'public-proof-{vlen}/status.json'),
        (run/'neon/flat.c',run/'neon/qcp/flat_goal.v',run/'neon-proof/status.json'),
        (run/f'rvv-{vlen}/flat.c',run/f'rvv-{vlen}/qcp/flat_goal.v',run/f'rvv-proof-{vlen}/status.json'),
        (pkg/'proof/scalar_helpers.c',run/'scalar/scalar_helpers_goal.v',run/'scalar/status.json'),
        (pkg/'proof/c/Bridge/output_scalar.c',run/'bridge/output_scalar_goal.v',run/'bridge/status.json'),
        (pkg/'proof/c/Bridge/public_compare.c',run/'bridge/public_compare_goal.v',run/'bridge/status.json')]
 bodies={};origins={};source_text={};definition_contract={}
 for source,goal,status in units:
  st=__import__('json').load(open(status));assert st.get('passed'),str(status)
  proved=proved_functions(goal.read_text())
  for name,(sig,body)in function_defs(source.read_text()).items():
   if name in bodies:assert code_tokens(bodies[name])==code_tokens(body),'different body for '+name
   bodies[name]=body
   if name in proved:
    origins[name]=str(goal);source_text[name]=source.read_text();definition_contract[name]=sig
 # Full shared header signature/contract equality has already been checked against each actual unit.
 headers=[library/'common/common_contracts.h',library/'neon/neon_contracts.h',library/f'rvv/rvv_contracts_vlen{vlen}.h']
 leaves=set(re.findall(r'\b((?:(?:qcpo_|qcp_p_|qcp_copy_|__riscv_vsetvl_)\w+|floor|qcp_floor_i64|qcp_floor_u64|qcp_assert))\s*\(',''.join(h.read_text()for h in headers)))
 closure={};queue=['equivalent'];missing=[]
 while queue:
  name=queue.pop()
  if name in closure:continue
  if name in leaves:closure[name]='audited shared library contract';continue
  if name not in origins:missing.append(name);closure[name]=None;continue
  children=callees(bodies[name]);closure[name]=sorted(children);queue+=sorted(children)
  for child in children-set(leaves):
   if child not in definition_contract:continue
   m=re.search(r'(?m)^[A-Za-z_][\w \t\*]*?\b'+re.escape(child)+r'\s*\([^;{}]*?\)\s*(/\*@.*?\*/)',source_text[name],re.S)
   assert m,'missing caller declaration/contract: '+name+' -> '+child
   def normalize(t):return re.sub(r'\s+','',re.sub(r'\b(?:static|inline)\b','',t))
   assert normalize(m.group())==normalize(definition_contract[child]),'caller contract differs: '+name+' -> '+child

 assert not missing,'no freshly proved body or shared library contract: '+str(missing)
 # The differential harness executes exactly the public helper implementation.
 helpers=function_defs((pkg/'proof/difftest/public_helpers.inc').read_text())
 for n in ('rdsum_get_i32','rdsum_put_i32','rdsum_equal_i32'):
  assert code_tokens(helpers[n][1])==code_tokens(bodies[n]),'difftest body differs: '+n
 return dict(vlen=vlen,closure=closure,proof_origins=origins)
