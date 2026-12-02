"""Gates identity / lowering / units of proof/check.py."""
from pathlib import Path
import json
import os
import re
import shutil
import sys

from common import (PKG, PROOF, GateError, callees_of, function_decls, function_defs, norm, repo_root, require, run, sha_file,
                    strip_coq_comments, tokens)

LANES = {128: 32, 256: 64, 512: 128}
KERNEL_X86 = 'xnn_x32_unpool_ukernel__sse2'
KERNEL_RVV = 'xnn_x32_unpool_ukernel__rvv'
# unit key -> description
UNITS = {'x86': dict(kind='kernel', entry=KERNEL_X86, logic='UnX86', stem='kernel', vlen=None)}
for _v in LANES:
    UNITS['rvv%d' % _v] = dict(kind='kernel', entry=KERNEL_RVV, logic='UnRvv%d' % _v, stem='kernel', vlen=_v)
for _v in LANES:
    UNITS['eq%d' % _v] = dict(kind='equiv', entry='equivalent', logic='UnEq%d' % _v, stem='equiv', vlen=_v)
X86_FLAGS = ['VEKTO_X86_BYTES_CHAR', 'VEKTO_X86_STORE_WORDS']      # memory-view flavour of the library header (words)


def gen_env(run_dir):
    env = dict(os.environ)
    env['VEKTO_LIB'] = str(PKG / 'contracts/lib')
    env['VEKTO_LOWERED'] = str(run_dir / 'lowered')
    return env


# ------------------------------------------------------------------------------------------------ identity

def gate_identity(context):
    ledger = context['ledger']
    root = repo_root()
    xnn = root / ledger['xnnpack']['path']
    require(xnn.is_dir(), 'XNNPACK checkout missing: ' + str(xnn))
    rc, head = run(['git', '-C', xnn, 'rev-parse', 'HEAD'])
    require(head.strip() == ledger['xnnpack']['commit'], 'XNNPACK commit is %s, expected %s' % (head.strip(), ledger['xnnpack']['commit']))
    for name, info in ledger['sources'].items():
        require(sha_file(PKG / info['path']) == info['sha256'], 'source changed: ' + info['path'])
        if 'xnnpack_file' in info:
            original = xnn / info['xnnpack_file']
            require(original.is_file() and sha_file(original) == sha_file(PKG / info['path']), 'impl differs from XNNPACK: ' + info['path'])
    for rel, digest in ledger['pins'].items():
        require(sha_file(PKG / rel) == digest, 'pinned file changed: ' + rel)
    require(sha_file(PKG / 'spec/observation.v') == sha_file(PKG / 'proof/coq/VektoSpec/Observation.v'), 'Observation.v differs from spec/observation.v')
    # the rule tool is the repository's approved version (pinned copy inside the package)
    tool = ledger['tool']
    require(sha_file(PKG / 'tools/rvv_ptr_lower/rvv_ptr_lower.py') == tool['rvv_ptr_lower_sha256'], 'rule tool in the package differs from the pinned sha256')
    repo_tool = root / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'
    repo_note = 'identical to the repository copy' if repo_tool.is_file() and sha_file(repo_tool) == tool['rvv_ptr_lower_sha256'] else 'repository copy differs or is absent (package copy is the pinned one)'
    # the contract library files are byte-identical to the shared library (SHA256SUMS lines)
    sums = {}
    for line in (PKG / 'contracts/lib/SHA256SUMS').read_text().splitlines():
        parts = line.split()
        if len(parts) == 2:
            sums[parts[1].lstrip('./')] = parts[0]
    for rel in ledger['library']['files']:
        require(rel in sums and sums[rel] == sha_file(PKG / 'contracts/lib' / rel), 'library file differs from SHA256SUMS: ' + rel)
    # no forbidden text in the hand-written Coq sources
    bad = re.compile(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Hypothesis|Hypotheses)\b')
    for p in sorted((PKG / 'proof/coq').rglob('*.v')) + sorted((PKG / 'proof/strategies').glob('*.v')):
        code = strip_coq_comments(p.read_text())
        require(not bad.search(code), 'forbidden declaration in ' + str(p.relative_to(PKG)))
    return {'sources': len(ledger['sources']), 'pins': len(ledger['pins']), 'xnnpack': head.strip(), 'rule_tool': repo_note}


# ------------------------------------------------------------------------------------------------ lowering

def gate_lowering(context):
    run_dir = context['run_dir']
    tool = PKG / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'
    rec = context['commands']
    result = {}
    for key, isa, src, extra in (('x86', 'x86', 'impl/x32-unpool-sse2.c', ['--do-while-normalise']), ('rvv', 'rvv', 'impl/x32-unpool-rvv.c', [])):
        out = run_dir / 'lowered' / key
        out.mkdir(parents=True, exist_ok=True)
        cmd = [sys.executable, tool, '--isa', isa] + extra + ['--out-dir', out, src]
        run(cmd, cwd=PKG, log=run_dir / 'logs' / ('lower_%s.log' % key), record=rec)
        stored = PROOF / 'lowered' / key
        names = sorted(p.name for p in stored.iterdir() if p.is_file())
        for name in names:
            require((out / name).is_file(), 'tool did not produce ' + name)
            require((out / name).read_bytes() == (stored / name).read_bytes(), 'lowered output differs from proof/lowered/%s/%s' % (key, name))
        extra_files = sorted(p.name for p in out.iterdir() if p.is_file() and p.name not in names)
        require(not extra_files, 'tool produced files that are not stored: %s' % extra_files)
        result[key] = {'files': names, 'flags': extra}
    return result


# ------------------------------------------------------------------------------------------------ units

CONTRACT_RE = re.compile(r'^(.*?)\(([^)]*)\)\s*(/\*@\s+With.*?\*/)\s*\Z', re.S)


def split_contract(header):
    m = CONTRACT_RE.match(header)
    require(m is not None, 'header without contract: ' + header[-200:])
    return norm(m.group(1)) + '(' + norm(m.group(2)) + ')', norm(m.group(3))


def decl_contracts(text, vlen=None):
    """{entry: (signature, contract)} of the kernel declarations in C text (bridge.c or an equivalence unit); VLANES is substituted
    by the lane count of `vlen` if given."""
    out = {}
    for m in re.finditer(r'(?ms)^(void\s+(\w+)\s*\([^)]*\))\s*(/\*@\s+With.*?\*/)\s*;', text):
        sig, contract = split_contract(m.group(1) + '\n' + m.group(3))
        if vlen is not None:
            contract = contract.replace('VLANES', str(LANES[vlen]))
        out[m.group(2)] = (sig, contract)
    return out


def bridge_contracts(vlen=None):
    return decl_contracts((PKG / 'proof/bridge/bridge.c').read_text(), vlen)


def compare_contract(unit_header, bridge_entry):
    sig, contract = split_contract(unit_header)
    return (sig, contract) == bridge_entry


def mutation_selftest(unit_header, bridge_entry):
    """every single-edit mutant of the contract text must be rejected; whitespace-only edits must be accepted."""
    sig, contract = bridge_entry
    toks = re.findall(r'\S+', contract)
    n_rejected = 0
    mutants = 0
    for i, t in enumerate(toks):
        edits = [toks[:i] + toks[i + 1:]]
        if re.fullmatch(r'\d+', t):
            edits.append(toks[:i] + [str(int(t) + 1)] + toks[i + 1:])
        if t in ('<', '<=', '&&', '*', '+', '==', '>=', '>'):
            swap = {'<': '<=', '<=': '<', '&&': '||', '*': '+', '+': '-', '==': '!=', '>=': '>', '>': '>='}[t]
            edits.append(toks[:i] + [swap] + toks[i + 1:])
        for e in edits:
            mutants += 1
            if not compare_contract(unit_header, (sig, ' '.join(e))):
                n_rejected += 1
    require(n_rejected == mutants and mutants > 50, 'contract comparison accepted %d of %d mutants' % (mutants - n_rejected, mutants))
    require(compare_contract(unit_header.replace(' ', '  ').replace('\n', '\n\n'), bridge_entry), 'whitespace-only edit rejected')
    return mutants


def gate_units(context):
    run_dir = context['run_dir']
    env = gen_env(run_dir)
    gen = PROOF / 'gen'
    rec = context['commands']
    info = {}
    for key, u in UNITS.items():
        d = run_dir / 'units' / key
        d.mkdir(parents=True, exist_ok=True)
        if key == 'x86':
            cmd = [sys.executable, gen / 'x86_unit.py', d]
        elif u['kind'] == 'kernel':
            cmd = [sys.executable, gen / 'rvv_unit.py', u['vlen'], d]
        else:
            cmd = [sys.executable, gen / 'equiv_unit.py', PKG, u['vlen'], d]
        run(cmd, env=env, log=run_dir / 'logs' / ('unit_%s.log' % key), record=rec)
    # the annotated kernel units add only comments to the rule-tool output: every function body keeps its tokens
    lowered = {'x86': (run_dir / 'lowered/x86/x32-unpool-sse2.normalized.c').read_text(),
               'rvv': (run_dir / 'lowered/rvv/x32-unpool-rvv.lowered.c').read_text()}
    for key, u in UNITS.items():
        if u['kind'] != 'kernel':
            continue
        text = (run_dir / 'units' / key / 'kernel.c').read_text()
        low = lowered['x86' if key == 'x86' else 'rvv']
        a_defs, l_defs = function_defs(text), function_defs(low)
        require(u['entry'] in a_defs and u['entry'] in l_defs, 'kernel not found: ' + u['entry'])
        require(tokens(a_defs[u['entry']][1]) == tokens(l_defs[u['entry']][1]), 'annotation changed the body tokens of ' + u['entry'] + ' in ' + key)
        extra = set(a_defs) - set(l_defs)
        require(not extra, 'annotation added function bodies in %s: %s' % (key, sorted(extra)))
        info[key] = {'body_tokens': len(tokens(a_defs[u['entry']][1]))}
    # contract identity: kernel unit == bridge == equivalence unit's declaration (whitespace normalisation only)
    mutants = 0
    for key, u in UNITS.items():
        if u['kind'] == 'kernel':
            text = (run_dir / 'units' / key / 'kernel.c').read_text()
            header = function_defs(text)[u['entry']][0]
            entry = bridge_contracts(u['vlen'])[u['entry']]
            require(compare_contract(header, entry), 'contract of %s in unit %s differs from proof/bridge/bridge.c' % (u['entry'], key))
            if key in ('x86', 'rvv256'):
                mutants += mutation_selftest(header, entry)
        else:
            text = (run_dir / 'units' / key / 'equiv.c').read_text()
            decls = decl_contracts(text)
            bc = bridge_contracts(None)
            for entry in (KERNEL_X86, KERNEL_RVV):
                require(entry in decls, 'equivalence unit does not declare ' + entry)
                require(decls[entry] == bc[entry], 'declaration of %s in %s differs from proof/bridge/bridge.c' % (entry, key))
            # spec.c is used verbatim: the function text of the unit equals spec.c's after the (expanded) include
            spec = (PKG / 'spec.c').read_text()
            body = spec[spec.index('void equivalent('):]
            require(norm(text).endswith(norm(body)), 'equivalence unit does not end with spec.c::equivalent verbatim')
            require(callees_of(function_defs(text)['equivalent'][1]) == {KERNEL_X86, KERNEL_RVV}, 'equivalent calls other functions')
    info['mutants_rejected'] = mutants
    info['contracts'] = 'identical (token for token, whitespace only)'
    return info
