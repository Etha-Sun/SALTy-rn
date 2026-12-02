"""build_goal.py <stem>: (once) StrategyCheck + compile of the strategy goal/proof into strat_out (logic path XtP); then compile the QCP goal of the unit.
Coq mappings: x16 libraries (work/proof/coq), XtLibG (x64/coq/XtLibG), XtP = strat_out, XtX24u_<stem> = gen_<stem>."""
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

d = Path(__file__).resolve().parent
W = d.parents[2]
R = Path('/srv/home/yuechunsun/tools/lean')
stem = sys.argv[1]
flags = json.loads((R / '.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
BLD = Path(os.environ.get('XT_BUILD', str(W)))
P = BLD / 'proof/coq'
slp, so = d / 'slp', d / 'strat_out'


def coqc(cwd, logic, f, extra=(), tmo=7200):
    cmd = ['timeout', str(tmo), 'prlimit', '--as=34359738368', str(R / '.local/qcp/env-exec.sh'), 'coqc'] + flags + [
        '-R', str(P / 'XtLib'), 'XtLib', '-R', str(P / 'VektoSpec'), 'VektoSpec', '-R', str(P / 'VektoRvv'), 'VektoRvv', '-R', str(P / 'X86Lib'), 'X86Lib',
        '-R', str(P / 'CommonLib'), 'CommonLib', '-R', str(W / 'x24/coq/XtLibG'), 'XtLibG', '-R', str(W / 'x24/coq/XtLibG8'), 'XtLibG8', '-R', str(W / 'x24/coq/XtLibG24'), 'XtLibG24', '-R', str(so), 'XtP', '-R', str(cwd), logic] + list(extra) + [f]
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr)[-1500:]


if not (so / 'xt_x86_strategy_proof.vo').exists():
    so.mkdir(exist_ok=True)
    r = subprocess.run([str(R / '.local/qcp/env-exec.sh'), 'StrategyCheck', '--arch=64', '--endian=little', '--coq-output-dir=' + str(so), '--coq-logic-path', 'XtP', '-slp', str(slp), 'XtP',
                        str(slp / 'xt_x86.strategies')], cwd=d, capture_output=True, text=True)
    print('StrategyCheck', r.returncode, (r.stdout + r.stderr)[-300:])
    shutil.copy(d / 'strat/xt_x86_strategy_proof.v', so / 'xt_x86_strategy_proof.v')
    for f in ('xt_x86_strategy_goal.v', 'xt_x86_strategy_proof.v'):
        print(f, coqc(so, 'XtP', f))
g = d / ('gen_' + stem)
goal = [p for p in g.glob('*_goal.v')][0]
print('goal', goal.name, coqc(g, 'XtX24u_' + stem, goal.name))
