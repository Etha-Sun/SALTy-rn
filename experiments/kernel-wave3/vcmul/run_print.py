from pathlib import Path
import json,subprocess
here=Path(__file__).resolve().parent
c=json.loads((here/"print01-command.json").read_text())
with (here/"print01.log").open("w") as f:
 r=subprocess.run(c,cwd=here/".build/seed01/annotated",stdout=f,stderr=subprocess.STDOUT,timeout=300)
print(r.returncode)
