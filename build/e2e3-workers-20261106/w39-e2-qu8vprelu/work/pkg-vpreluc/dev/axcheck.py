#!/usr/bin/env python3
"""dev: check the Print Assumptions output of a Checked.v log against the STANDARD allowlist.  usage: axcheck.py <log> [<log> ...]"""
import os
import re
import sys

allow = set()
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proof", "allowlist.txt")):
    l = l.strip()
    if l and not l.startswith("#"):
        allow.add(l.split()[0])
rc = 0
for p in sys.argv[1:]:
    t = open(p).read()
    reports = t.count("Axioms:") + t.count("Closed under the global context")
    names = set(re.findall(r"^([A-Za-z_][A-Za-z_0-9.]*)\s*:", t, re.M)) - {"Axioms"}
    bad = sorted(n for n in names if n not in allow and n.split(".")[-1] not in {a.split(".")[-1] for a in allow})
    forb = "addr_of_arrow_field_inv" in t
    print(p, "reports:", reports, "unexpected:", bad, "forbidden:", forb)
    if bad or forb:
        rc = 1
sys.exit(rc)
