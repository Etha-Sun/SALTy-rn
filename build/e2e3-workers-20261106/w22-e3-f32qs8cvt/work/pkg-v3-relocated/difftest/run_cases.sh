#!/usr/bin/env bash
cd "$(dirname "$0")"
python3 cases.py r1/cases.summary.json > ../logs/cases.log 2>&1
echo "rc=$?" >> ../logs/cases.log
