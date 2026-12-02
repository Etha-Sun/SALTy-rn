from pathlib import Path
import os
PKG=Path(__file__).resolve().parents[1]
LIB=PKG/'contracts/intrinsics-v1.7.5'
def find_root():
    for p in PKG.parents:
        if (p/'.local/qcp/env-exec.sh').is_file(): return p
    return None
REPO=find_root()
TOOLS=Path(os.environ.get('VEKTO_ISA_TOOLS', str(REPO/'research/sol-pipeline-comparison-20261030/tools') if REPO else ''))
QCP=Path(os.environ.get('VEKTO_QCP_HOME', str(REPO/'.local/qcp') if REPO else ''))
