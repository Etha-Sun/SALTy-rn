"""Thin subprocess wrappers used by proof/check.py: run difftest/lane_run.py and difftest/rvv_mem_run.py into a directory."""
import os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def _run(script, out):
    r = subprocess.run([sys.executable, os.path.join(HERE, script), out], capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr)[-300:]


def run_lane(out):
    return _run('lane_run.py', out)


def run_mem(out):
    return _run('rvv_mem_run.py', out)
