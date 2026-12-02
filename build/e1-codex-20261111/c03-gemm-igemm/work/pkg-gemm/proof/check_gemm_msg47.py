#!/usr/bin/env python3
"""Authoritative MSG47 GEMM gate entry; legacy gates retain their historical scope."""
from pathlib import Path
import runpy
runpy.run_path(str(Path(__file__).resolve().parent/'msg47/check.py'),run_name='__main__')
