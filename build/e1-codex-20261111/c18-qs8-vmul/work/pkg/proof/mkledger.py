from environment import repo_root
import pathlib,hashlib,json
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.6'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
manifest=L/'SHA256SUMS';assert sha(manifest)=='c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f'
files={str(p.relative_to(P)):sha(p) for p in sorted(P.rglob('*')) if p.is_file() and '__pycache__' not in p.parts and p.name!='ledger.json'}
ext={str(manifest):sha(manifest)}
for line in manifest.read_text().splitlines():
 h,n=line.split(maxsplit=1);p=L/n.strip();assert sha(p)==h,n;ext[str(p)]=h
for n in ['.local/qcp/env-exec.sh','.local/qcp/runtime/coq-flags.json','.local/qcp/QCP-V2.1.4/linux-binary/symexec','.local/qcp/runtime/bin/qcp','.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck','.local/qcp/coq-8.20.1/bin/coqc']:
 p=R/n
 if p.exists():ext[str(p)]=sha(p)
for n in ['gen_chk.py','neon_table.py']:
 p=R/'build/e2e3-workers-20261106/w31-intr-neon/work/gen'/n;ext[str(p)]=sha(p)
p=R/'build/e2e3-workers-20261106/w32-intr-rvv-hvx/work/inventory.json';ext[str(p)]=sha(p)
for n in ['/usr/bin/gcc',__import__('sys').executable]:
 p=pathlib.Path(n);ext[str(p)]=sha(p)
T=R/'research/sol-pipeline-comparison-20261030/tools'
for n in ['ziglang/zig','qemu-aarch64-static','qemu-riscv64-static','qemu-11.1.3-dl/x/usr/bin/qemu-aarch64','qemu-11.1.3-dl/x/usr/bin/qemu-riscv64']:
 p=T/n;ext[str(p)]=sha(p)
ext.update(json.loads((P/'cex/xnnpack-pins.json').read_text()))
allow=R/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt';ext[str(allow)]=sha(allow)
x={'schema':'vekto-e1-c18-evidence-v1','main_result':'original strict counterexample; public body interfaces and conditional tolerance [VEKTO-R-候选]','unified_library':str(L),'rule_tool':'tools/rvv_ptr_lower/rvv_ptr_lower.py','neon_config':'tools/rvv_ptr_lower/config-neon-xc.json','allowlist':str(allow),'source_commits':{'A':'be16280c7812a7459c26c3ce82a47339a3d07718','Bopt':'80feb4564cb470de301062109b6f89db672bdf9d','XNNPACK':'867d5a344790802ee067be62f572c2e2722bf6fb'},'originals':{p.name:sha(p) for p in (P/'impl').glob('*.c')},'environment':{'ARM':'FPCR=0, AArch64','RVV':'frm=RNE, VLEN 128/256/512','compiler':'-ffp-contract=off','observation':'strict byte equality; tolerance1 separately [VEKTO-R-候选]','memory':'input/output disjoint [VEKTO-C-018]; A inputs batch+7 readable bytes'},'package_files':files,'external_files':ext,'closure':{'whole_kernel_proved':True,'tolerance_proved':True,'tolerance_domain':'positive binary32 scale in [2^-16,2^8), signed8 output zero point; XNNPACK candidate [VEKTO-C-候选]','strict_counterexample':True}}
(P/'ledger.json').write_text(json.dumps(x,ensure_ascii=False,indent=2))
print('package',len(files),'external pins',len(ext))
