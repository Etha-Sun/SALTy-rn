#!/usr/bin/env python3
import json,os,pathlib,sys
if os.environ.get('VEKTO_QCP_HOME'):
 home=pathlib.Path(os.environ['VEKTO_QCP_HOME'])
else:
 root=pathlib.Path(os.environ['VEKTO_REPO_ROOT']) if os.environ.get('VEKTO_REPO_ROOT') else next(p for p in pathlib.Path(__file__).resolve().parents if (p/'.local/qcp/runtime/coq-flags.json').is_file())
 home=root/'.local/qcp'
cmd=[str(home/'env-exec.sh'),*json.loads((home/'runtime/coq-flags.json').read_text())['flags'][1:],*sys.argv[1:]]
os.execv(cmd[0],cmd)
