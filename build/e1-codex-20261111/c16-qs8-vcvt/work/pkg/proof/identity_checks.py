"""Source identity and published operation coverage checks."""
import re
from pathlib import Path
def check(PKG,root,lib):
    def coverage():
        for side,path,heads in [
            ('NEON',PKG/'impl/qs8-vcvt.A-neon.c',[lib/'neon/neon_contracts.h']),
            ('RVV',PKG/'impl/qs8-vcvt.Bopt-rvv.c',[lib/f'rvv/rvv_contracts_vlen{v}.h' for v in [128,256,512]])]:
            src=re.sub(r'/\*.*?\*/|//[^\n]*','',path.read_text(),flags=re.S)
            names=set(re.findall(r'\b(__riscv_\w+|v(?:dup|ld|sub|shl|qrd|qadd|qmov|st|reinterpret|ext)\w*)\s*\(',src))
            for h in heads:
                for name in names:
                    provider='qcpo_'+name if side=='NEON' else (name if name.startswith('__riscv_vsetvl') else 'qcp_p_'+name.removeprefix('__riscv_'))
                    assert re.search(r'\b'+provider+r'\s*\(',h.read_text()),(provider,h)
    coverage()
    def body_tokens():
        def body(p):
            s=re.sub(r'/\*.*?\*/|//[^\n]*','',p.read_text(),flags=re.S)
            s=s[s.index('\n{'):]
            return re.findall(r'\w+|[^\s]',s)
        assert body(PKG/'impl/qs8-vcvt.A-neon.c')==body(root/'benchmark/XNNPACK/src/qs8-vcvt/gen/qs8-vcvt-neon-u8.c')
    body_tokens()
