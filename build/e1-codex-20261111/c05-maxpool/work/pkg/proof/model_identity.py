"""Development cache guards for Coq's compiled-library dependency identity."""
from pathlib import Path
import hashlib
NAMES=['NeonLib','VektoRvv','MaxPool']
def compiled_model(model):
    model=Path(model)
    return {str(p.relative_to(model)):hashlib.sha256(p.read_bytes()).hexdigest()
            for n in NAMES for p in sorted((model/n).glob('*.vo'))}
def recorded_model(status):
    if 'compiled_model_sha256'in status:return status['compiled_model_sha256']
    for command in status.get('commands',[]):
        argv=command['argv'];paths={argv[i+2]:Path(argv[i+1])for i,x in enumerate(argv[:-2])if x=='-Q'and argv[i+2]in NAMES}
        if set(paths)==set(NAMES):
            return {str(Path(n)/p.name):hashlib.sha256(p.read_bytes()).hexdigest()
                    for n,path in paths.items()for p in sorted(path.glob('*.vo'))}
    raise AssertionError('Missing compiled-model provenance for development cache')
def check_cached_model(status,current):
    old=recorded_model(status);assert old
    assert all(current.get(n)==h for n,h in old.items()),'Compiled model differs: use a fresh foundation (no --foundation-run/--bootstrap-run).'
