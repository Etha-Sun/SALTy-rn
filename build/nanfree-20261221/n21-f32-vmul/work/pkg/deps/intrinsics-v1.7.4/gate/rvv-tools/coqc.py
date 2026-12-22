#!/usr/bin/env python3
"""Run coqc with the QCP flags (coq-flags.json) inside env-exec.sh.  usage: coqc.py [extra -R/-Q flags] file.v"""
import json, subprocess, sys, os

ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FLAGS = '/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'


def main():
    fl = json.load(open(FLAGS))['flags']
    # fl = ["qcp-env", "coqc", "-q", ...]; run coqc with the same flags
    cmd = [ENV] + fl[1:] + sys.argv[1:]
    sys.exit(subprocess.call(cmd))


main()
