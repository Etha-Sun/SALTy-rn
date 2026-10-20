"""Keep this wave's sanitized quota records separate from historical campaigns."""
from pathlib import Path
import importlib.util,time,json
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
spec=importlib.util.spec_from_file_location('historical_quota_watch',ROOT/'experiments/integration-wave2/quota_watch.py')
watch=importlib.util.module_from_spec(spec)
spec.loader.exec_module(watch)
watch.HERE=HERE
while not (HERE/'MONITOR-DONE').exists():
 if watch.check()['closing']:break
 deadline=time.monotonic()+1800
 while time.monotonic()<deadline and not (HERE/'MONITOR-DONE').exists():time.sleep(1)
