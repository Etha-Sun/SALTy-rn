#!/usr/bin/env python3
import argparse,json
from pathlib import Path
from scan_goal import scan_file
a=argparse.ArgumentParser();a.add_argument('goal');a.add_argument('--out',required=True);args=a.parse_args()
n,bad,atoms=scan_file(args.goal);st=dict(passed=n>0 and not bad,vc_count=n,lhs_atoms=atoms,duplicate_address_vcs=bad,scope='textual address equality for pointsto/undef structure atoms')
Path(args.out).write_text(json.dumps(st,indent=2)+'\n');print(st);raise SystemExit(0 if st['passed']else 1)
