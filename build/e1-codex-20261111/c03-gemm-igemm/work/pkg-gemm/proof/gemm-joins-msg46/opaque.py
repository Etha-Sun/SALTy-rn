"""Hide only exact pure histories in transparent Coq definitions, like c04/25f."""
from pathlib import Path
import re,json,hashlib
from joins import build as inline_build,tokens

class Expression:
    def __init__(self,s):self.ts=re.findall(r'==|\w+|[^\s]',s);self.i=0
    def get(self):v=self.ts[self.i];self.i+=1;return v
    def peek(self):return self.ts[self.i]if self.i<len(self.ts)else''
    def parse(self,level=0):
        tok=self.get()
        if tok=='(':
            if self.peek()=='uintptr_t':self.get();assert self.get()==')';left=self.parse(100)
            else:left=self.parse();assert self.get()==')'
        elif tok=='-':left='(-'+self.parse(100)+')'
        elif self.peek()=='(':
            self.get();args=[]
            if self.peek()!=')':
                while True:
                    args.append(self.parse())
                    if self.peek()!=',':break
                    self.get()
            assert self.get()==')';left='('+tok+' '+' '.join(args)+')'
        else:left=tok
        prec={'==':1,'+':2,'-':2,'*':3,'/':3,'%':3}
        while self.peek()in prec and prec[self.peek()]>=level:
            op=self.get();right=self.parse(prec[op]+1)
            if op=='=='and re.fullmatch(r'av\w+',left):left='(fp32_eq '+left+' '+right+')'
            elif op=='/':left='(Z.quot '+left+' '+right+')'
            else:left='('+left+' '+{'==':'='}.get(op,op)+' '+right+')'
        return left
    def all(self):r=self.parse();assert self.i==len(self.ts),(self.ts[self.i:],r);return r

def build(s,vlen=128,selected=None):
    full,a=inline_build(s,vlen,selected);definitions=[];extern=[]
    for site in a['sites']:
        if site['role']!='unroll-stage':continue
        old=site['assertion'];name='h46_r'+str(site['mr'])+'_'+site['phase']+'_'+str(site['stage'])
        conditions=site['history_constraints']+site['scalar_constraints']
        scalars=list(dict.fromkeys(re.findall(r'\bav\w+\b',' '.join(conditions))))
        regs=re.findall(r'\((V\d_\d):list Z\)',old)
        results=[x for x in re.findall(r'\((J46R\d+):list Z\)',old)]
        tails=[x for x in re.findall(r'\((J46T\d+):list Z\)',old)]
        pointers=['w0','w1']if site['phase']=='main'else['w']
        zargs=['CAP','N0','KC0','nc','k','vl','BW0']+pointers
        args=zargs+['A','W','M']+scalars+regs+results
        terms=[]
        for c in conditions:
            c=re.sub(r'Zlength\((J46T\d+)\)==\d+-vl',r'Zlength(\1)==CAP-vl',c)
            c=re.sub(r'\(uintptr_t\)\((w[01]?)(?:\s*\+\s*(\d+))?\)',lambda m:'('+m[1]+(' + 4*'+m[2]if m[2]else'')+')',c)
            c=re.sub(r'\(uintptr_t\)(w[01]?)\b',r'\1',c)
            assert 'uintptr_t'not in c,c
            terms.append(Expression(c).all())
        definition='Definition '+name+' ('+' '.join(zargs)+':Z) (A:list (list fp32)) (W:list fp32) (M:list Z) '+('('+' '.join(scalars)+':fp32) 'if scalars else'')+'('+' '.join(regs+results)+':list Z) : Prop :=\n  exists ('+' '.join(tails)+':list Z),\n    '+' /\\\n    '.join(terms)+'.\n'
        definitions.append(definition)
        typ=['Z']*len(zargs)+['list (list fp32)','list fp32','list Z']+['fp32']*len(scalars)+['list Z']*len(regs+results)+['Prop']
        extern.append('('+name+' : '+' -> '.join(typ)+')')
        Cargs=[str(vlen//(16 if site['phase']=='main'else 8))]+args[1:]
        app=name+'('+','.join(Cargs)+')'
        part=' && '.join(conditions)
        assert part in old
        new=old.replace(part,app)
        for t in tails:new=new.replace(' ('+t+':list Z)','')
        assert full.count(old)==1;full=full.replace(old,new);site['assertion']=new
        site.update(history_definition=name,history_parameters=args,hidden_tails=tails,logical_lists=site['logical_lists']-len(tails),opaque_history=True)
    if definitions:
        at=full.index('void test_rvv(')
        pre='/*@ Import Coq Require Import C03Msg46.History */\n/*@ Extern Coq\n'+'\n'.join(extern)+' */\n'
        full=full[:at]+pre+full[at:]
    assert tokens(full)==tokens(s)
    header='From Coq Require Import ZArith List.\nFrom AUXLib Require Import ListLib.\nFrom SimpleC.SL Require Import FloatLib.\nFrom NeonLib Require Import NeonLib.\nFrom VektoRvv Require Import RvvModel.\nLocal Open Scope Z_scope.\n'
    return full,a,header+'\n'.join(definitions)
