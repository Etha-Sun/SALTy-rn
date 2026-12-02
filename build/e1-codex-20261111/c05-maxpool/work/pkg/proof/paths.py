import json
from pathlib import Path
def ledger(pkg):
    pkg=Path(pkg).resolve()
    result=json.loads((pkg/'ledger.json').read_text())
    for item in result['pinned_tools'].values():
        if not Path(item['path']).is_absolute():item['path']=str(pkg/item['path'])
    return result
