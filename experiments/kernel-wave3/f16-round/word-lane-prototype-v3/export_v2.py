"""Diagnostic only: dump exact Z3 tasks for v2's four scalar gaps."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE=Path(__file__).resolve().parent
MODEL=HERE.parents[1]/'f16-native32-fabs-v1'
source=HERE.parent/'word-lane-prototype-v2/case/prototype.c'
work=Path(sys.argv[1]).resolve()
if not work.is_relative_to(Path('/tmp')) or work.exists():
    raise ValueError('Fresh /tmp output required')
work.mkdir()
command=[sys.executable,str(MODEL/'frama-c.py'),'-wp-model','Bytes','-machdep','gcc_x86_64',
         '-warn-special-float','none','-wp','-wp-rte','-wp-prover','z3','-wp-timeout','1',
         '-wp-memlimit','1024','-wp-par','32','-wp-cache','none','-wp-msg-key','prover:pp_task',
         '-wp-out',str(work/'export'),'-wp-report-json',str(work/'raw.json'),
         '-wp-fct','wl_nonnan_unique,wl_abs_word,wl_encode_value,wl_load_word',str(source)]
launcher=['bwrap','--ro-bind','/','/','--bind','/tmp','/tmp','--dev','/dev','--proc','/proc',
          '--unshare-net','--chdir',str(source.parent),*command]
(work/'command.json').write_text(json.dumps(launcher,indent=2)+'\n')
(work/'source-sha256').write_text(hashlib.sha256(source.read_bytes()).hexdigest()+'\n')
with (work/'stdout.log').open('w') as log:
    result=subprocess.run(launcher,stdout=log,stderr=subprocess.STDOUT,timeout=120)
out=HERE/'diagnostics/exact-z3-v2'
out.mkdir(parents=True,exist_ok=False)
import shutil
for p in work.iterdir():
    if p.is_dir(): shutil.copytree(p,out/p.name)
    else: shutil.copyfile(p,out/p.name)
print('exit',result.returncode,'saved',out)
