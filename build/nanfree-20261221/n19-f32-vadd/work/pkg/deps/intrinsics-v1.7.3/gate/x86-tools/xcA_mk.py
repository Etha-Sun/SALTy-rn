#!/usr/bin/env python3
"""xcA_mk.py : build drafts (scratch/xcA/draft_<lemma>.v) / manual files (lib/x86/xcheck/manual/<lemma>.v) from tools/xcA_proofs.py"""
import sys, os, re, json
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
XD = os.path.join(HERE, 'scratch', 'xcA')
MAN = os.path.join(HERE, 'lib', 'x86', 'xcheck', 'manual')

def gen(lemma):
    man = json.load(open(os.path.join(XD, 'xc_manifest.json')))
    f = [x for x in man['files'] if x['lemma'] == lemma][0]
    t = open(os.path.join(XD, f['file'])).read()
    i = t.index('Lemma ' + lemma + ' ')
    hdr, body = t[:i], t[i:]
    stmt, proof = body.split('\nProof.', 1)
    return f, hdr, stmt, 'Proof.' + proof

def delta(proof, drop=()):
    m = re.search(r'cbv beta delta \[([^\]]*)\]', proof)
    names = [n for n in m.group(1).split() if n.split('.')[-1] not in drop]
    return ' '.join(names)

def build(lemma, helpers, tac, final, tag=None):
    tag = tag or lemma
    f, hdr, stmt, proof = gen(lemma)
    body = helpers + '\n' + stmt + '\n' + 'Proof.\n' + tac + '\nQed.\n'
    if final:
        open(os.path.join(MAN, lemma + '.v'), 'w').write(body)
    else:
        open(os.path.join(XD, 'draft_%s.v' % tag), 'w').write(hdr + body)
    return f['pk']
