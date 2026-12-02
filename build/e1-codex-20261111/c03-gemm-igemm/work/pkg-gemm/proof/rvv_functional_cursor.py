"""MSG43 annotation-only integer address guards; preserve MSG41 artifacts."""
import re
from rvv_functional import build as previous_build
from rvv_functional import tokens

def repair_annotations(text):
    count=0
    def ann(m):
        nonlocal count
        def guard(g):
            nonlocal count
            count+=1
            return 'nc*((uintptr_t)'+g[1]+'-('+g[2]+'))==0'
        return re.sub(r'nc\*\((c[0-3])-\((BC0\+[0-3]\*SC0\+4\*\(N0-nc\))\)\)==0',guard,m[0])
    fixed=re.sub(r'/\*@.*?\*/',ann,text,flags=re.S)
    assert count==10,count
    assert tokens(fixed)==tokens(text)
    return fixed,dict(cursor_integer_guards=count,C_tokens_unchanged=True,annotation_only=True)

def build(src,vlen=128,do_while_normalise=False,vl_context=False):
    assert do_while_normalise and vl_context
    text,audit=previous_build(src,vlen,do_while_normalise,vl_context)
    fixed,extra=repair_annotations(text)
    return fixed,dict(audit,**extra)
