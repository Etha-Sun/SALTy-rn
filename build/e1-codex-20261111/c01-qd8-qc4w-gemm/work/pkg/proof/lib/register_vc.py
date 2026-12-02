"""Normalize only local-register representation atoms which change in a VC.
All other register predicates remain opaque, avoiding unnecessary frame work.
Every generated rewrite is checked as part of the unchanged original VC.
"""
import re

def register_normalizations(goal,prop):
    if prop.endswith('_pure'):return ''
    definition=prop+'_aux' if 'Definition '+prop+'_aux :=' in goal else prop
    m=re.search(r'Definition '+re.escape(definition)+r' :=(.*?)(?=\nDefinition |\nModule Type)',goal,re.S)
    if not m or '|--' not in m[1]:return ''
    chunk=m[1].split(') \\/')[0]
    pre,post=chunk.split('|--',1)
    pattern=r'UndefStructPred(\w+)\s*\(\s*&\s*\(\s*"(\w+)"\s*\)\s*\)'
    pairs=set(re.findall(pattern,pre)) ^ set(re.findall(pattern,post))
    code=''
    for ty,var in sorted(pairs):
        atom='UndefStructPred%s (&("%s"))'%(ty,var)
        code+='let RP:=eval unfold UndefStructPred%s in (%s) in change (%s) with RP;'%(ty,atom,atom)
        code+='try rewrite (eval_addr (RE_addr_of (LE_var "%s")) (FET_alias "%s"));'%(var,ty)
    return code
