"""MSG-02q: audit actual generated copy bodies used by the native replay.
This is fidelity evidence, not a proof of the copy implementation.
"""
import json
import re

COPIES=('qcp_copy_float32x4_t','qcp_copy_uint32x4_t')

def uncomment(s): return re.sub(r'/\*.*?\*/|//[^\n]*',' ',s,flags=re.S)
def ws(s): return re.sub(r'\s+','',s)

def source_check(harness,unit,body,unit_path,header_path,header):
    h,u,b=map(uncomment,(harness,unit,body))
    if '#include '+json.dumps(str(unit_path)) not in h: raise ValueError('native harness omits generated unit')
    if '#include '+json.dumps(str(header_path)) not in u: raise ValueError('native unit omits generated native header')
    if not re.search(r'#\s*define\s+DUT\s+test_neon\b',h) or not re.search(r'\bDUT\s*\(',h):
        raise ValueError('native harness does not call test_neon')
    if unit[unit.index('void test_neon('):]!=body: raise ValueError('native function differs from rule output')
    counts={}
    for name in COPIES:
        override=r'(?m)^\s*#\s*(?:define|undef)\s+'+name+r'\b'
        if re.search(override,h+'\n'+u): raise ValueError('copy is redefined outside generated header: '+name)
        if re.search(r'(?m)^\s*(?:static\s+)?(?:inline\s+)?void\s+'+name+r'\s*\(',h+'\n'+u):
            raise ValueError('replacement copy function: '+name)
        counts[name]=len(re.findall(r'\b'+name+r'\s*\(',b))
        if counts[name]==0: raise ValueError('copy never called: '+name)
        if len(re.findall(r'(?m)^#define\s+'+name+r'\(',header))!=1:
            raise ValueError('generated copy definition inventory: '+name)
    return counts

def check(harness,unit,body,unit_path,header_path,header):
    counts=source_check(harness,unit,body,unit_path,header_path,header)
    negatives=[('missing_include',harness,unit.replace('#include '+json.dumps(str(header_path)),'')),
               ('redefined_copy',harness+'\n#define '+COPIES[0]+'(a,b) ((void)0)\n',unit),
               ('undefined_copy',harness,unit+'\n#undef '+COPIES[1]+'\n'),
               ('missing_calls',harness,unit.replace(COPIES[0]+'(', 'ignored_copy('))]
    rejected=[]
    for tag,h,u in negatives:
        try: source_check(h,u,body,unit_path,header_path,header)
        except ValueError: rejected.append(tag)
        else: raise ValueError('copy fidelity mutation escaped: '+tag)
    return dict(copy_calls=counts,mutations_rejected=rejected,
                fidelity='native differential replay of original generated body; not a body proof')

def cpp_check(cpp,header):
    for name in COPIES:
        definitions=re.findall(r'(?m)^#define\s+'+name+r'\([^\n]*',cpp)
        original=re.findall(r'(?m)^#define\s+'+name+r'\([^\n]*',header)
        if len(definitions)!=1 or len(original)!=1 or ws(definitions[0])!=ws(original[0]):
            raise ValueError('preprocessed copy definition changed: '+name)
        if re.search(r'(?m)^#undef\s+'+name+r'\b',cpp): raise ValueError('preprocessed copy was undefined: '+name)
        if len(re.findall(r'qcp_xc_distinct\s*\(\s*"'+name+'"',cpp))==0:
            raise ValueError('preprocessed native body does not expand original copy: '+name)

RVV_COPIES=('qcp_p_copy_vfloat32m8_t','qcp_p_copy_vuint32m8_t')
def rvv_source_check(harness,unit,body,unit_path,header_path,header):
    h,u,b=map(uncomment,(harness,unit,body))
    if '#include '+json.dumps(str(unit_path)) not in h: raise ValueError('RVV native harness omits generated unit')
    if '#include '+json.dumps(str(header_path)) not in u and '#include '+json.dumps(header_path.name) not in u: raise ValueError('RVV native unit omits generated header')
    if unit[unit.index('void test_rvv('):]!=body[body.index('void test_rvv('):]:
        raise ValueError('RVV native function differs from rule output')
    counts={}
    for name in RVV_COPIES:
        if re.search(r'(?m)^\s*#\s*(?:define|undef)\s+'+name+r'\b',h+'\n'+u): raise ValueError('RVV copy macro override')
        if re.search(r'\bvoid\s+'+name+r'\s*\(',h+'\n'+u): raise ValueError('RVV replacement copy definition')
        counts[name]=len(re.findall(r'\b'+name+r'\s*\(',b))
        if counts[name]==0: raise ValueError('RVV copy not called')
        if len(re.findall(r'static inline void\s+'+name+r'\s*\(',header))!=1: raise ValueError('RVV header copy inventory')
    return counts

def rvv_cpp_check(cpp,header):
    for name in RVV_COPIES:
        pat=r'static inline void\s+'+name+r'\s*\([^)]*\)\s*\{[^}]*\}'
        defined=re.findall(pat,cpp);original=re.findall(pat,header)
        if len(defined)!=1 or len(original)!=1 or ws(defined[0])!=ws(original[0]): raise ValueError('RVV preprocessed copy body changed')
        if len(re.findall(r'\b'+name+r'\s*\(',cpp))<2: raise ValueError('RVV copy body not used')
        if re.search(r'(?m)^#(?:define|undef)\s+'+name+r'\b',cpp): raise ValueError('RVV preprocessed copy override')
