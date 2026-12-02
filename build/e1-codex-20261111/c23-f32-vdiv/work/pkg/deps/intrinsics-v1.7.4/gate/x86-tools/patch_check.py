p = 'lib/x86/check.py'
t = open(p).read()
t = t.replace("for f in ('X86Base.v', 'X86Range.v', 'X86Lib.v', 'xcheck/Xtac.v', 'difftest/DiffBase.v'):",
              "for f in ('X86Base.v', 'X86Range.v', 'X86Lib.v', 'xcheck/Xtac.v', 'xcheck/XFloat.v', 'xcheck/XLane.v', 'difftest/DiffBase.v'):")
t = t.replace("for f in ('X86Base.v', 'X86Range.v', 'X86Lib.v', 'Xtac.v', 'DiffBase.v'):",
              "for f in ('X86Base.v', 'X86Range.v', 'X86Lib.v', 'Xtac.v', 'XFloat.v', 'XLane.v', 'DiffBase.v'):")
t = t.replace("r = run([sys.executable, os.path.join(HERE, 'xcheck/xcheck_gen.py'), inv, XC], log='xcheck_gen.log')",
              "r = run([sys.executable, os.path.join(HERE, 'xcheck/xcheck_gen.py'), inv, XC], log='xcheck_gen.log', env=dict(os.environ, W30_ORIG=ORIG))")
t = t.replace("for f in ('X86Base.vo', 'X86Range.vo', 'X86Lib.vo', 'Xtac.vo', 'Xtac.v'):\n        shutil.copy(os.path.join(LIB, f), XC)",
              "for f in ('X86Base.vo', 'X86Range.vo', 'X86Lib.vo', 'Xtac.vo', 'XFloat.vo', 'XLane.vo', 'Xtac.v', 'XFloat.v', 'XLane.v'):\n        shutil.copy(os.path.join(LIB, f), XC)")
t = t.replace("statements=len(man['statements']), kinds={k: sum(1 for s in man['statements'] if s['kind'] == k) for k in set(s['kind'] for s in man['statements'])})",
              "statements=len(man['files']), kinds={k: sum(1 for s in man['files'] if s['kind'] == k) for k in set(s['kind'] for s in man['files'])},\n                            manual=sum(1 for s in man['files'] if s.get('status') == 'manual'), copies=len(man.get('copies', [])),\n                            copies_not_identical=[c['cname'] + '/' + c['pk'] for c in man.get('copies', []) if not c.get('identical') and not c.get('same_up_to_order')])")
# Admitted scan of the generated files
t = t.replace("    xres = par(xone, man['files'])\n",
              "    admitted = [f['lemma'] for f in man['files'] if re.search(r'\\bAdmitted\\b|\\badmit\\b', re.sub(r'\\(\\*.*?\\*\\)', '', open(os.path.join(XC, f['file'])).read(), flags=re.S).split('Print Assumptions')[0])]\n    xres = par(xone, man['files'])\n")
t = t.replace("    gate('G8c cross-check lemmas compile (%d files; %d pending listed in PENDING.json)' % (len(man['files']), len(pending)), not failed, failed[:20])",
              "    gate('G8c cross-check lemmas compile (%d files; %d pending listed in PENDING.json)' % (len(man['files']), len(pending)), not failed, failed[:20])\n    badadm = [l for l in admitted if l not in pend_ids]\n    gate('G8d no generated cross-check lemma is Admitted unless it is listed as PENDING', not badadm, badadm[:20])\n    pending = [p for p in pending] + [dict(lemma=l, reason='generated file contains Admitted') for l in admitted if l in pend_ids and l not in [q.get('lemma') for q in pending if isinstance(q, dict)]]")
open(p, 'w').write(t)
print(t.count('XLane'), t.count('W30_ORIG'), t.count('G8d'))
