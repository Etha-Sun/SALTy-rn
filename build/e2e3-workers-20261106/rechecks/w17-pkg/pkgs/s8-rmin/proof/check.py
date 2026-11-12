#!/usr/bin/env python3
"""Sole final entry of this package:  python3 proof/check.py --jobs 32 --run-dir <empty dir>
The gate engine is shared by the five s8/u8 rmin/rmax/rminmax packages (work/lib/engine/check_engine.py)."""
import sys
from pathlib import Path

here = Path(__file__).resolve()
for parent in here.parents:
    if (parent / 'lib/engine/check_engine.py').is_file():
        sys.path.insert(0, str(parent / 'lib/engine'))
        break
else:
    sys.exit('cannot find lib/engine/check_engine.py above ' + str(here))
import check_engine
check_engine.run(here)
