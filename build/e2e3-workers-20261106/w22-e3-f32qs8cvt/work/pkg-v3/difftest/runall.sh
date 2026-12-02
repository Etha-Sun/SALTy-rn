#!/usr/bin/env bash
cd "$(dirname "$0")"
python3 run_exh.py r1/exh_inctr.json inctr > ../logs/exh_inctr.log 2>&1
python3 run_exh.py r1/exh_offctr.json offctr > ../logs/exh_offctr.log 2>&1
