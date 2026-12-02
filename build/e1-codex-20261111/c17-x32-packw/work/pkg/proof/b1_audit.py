#!/usr/bin/env python3
"""Run the reviewed B1 scanner, retaining its documented textual limits."""
from pathlib import Path
import hashlib, importlib.util, json, tempfile

HERE = Path(__file__).resolve().parent

def run(goals, out):
    spec = importlib.util.spec_from_file_location('c17_b1_scan', HERE/'scan_goal.py')
    scanner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scanner)
    records = []
    with tempfile.TemporaryDirectory(prefix='c17-b1-') as directory:
        test = Path(directory)/'mutation_goal.v'
        test.write_text('Definition mutant :=\n((p) # UInt |-> 1)\n** ((p) # UInt |->_)\n|-- emp\n.\n')
        nvc, bad, natoms = scanner.scan_file(test)
        assert nvc == 1 and natoms == 2 and len(bad) == 1, 'duplicate-address negative control escaped'
        for index, original in enumerate(map(Path, goals)):
            # Current QCP emits explicit : Prop; the reviewed scanner expects :=.
            import re
            text = original.read_text()
            text = re.sub(r'^(Definition \w+)\s*:\s*Prop\s*:=', r'\1 :=', text, flags=re.M)
            normalized = Path(directory)/(str(index)+'_goal.v')
            normalized.write_text(text)
            nvc, bad, natoms = scanner.scan_file(normalized)
            assert nvc > 0 and natoms > 0, (str(original), 'vacuous scan')
            assert not bad, (str(original), bad)
            records.append(dict(file=str(original), sha256=hashlib.sha256(original.read_bytes()).hexdigest(),
                                vcs=nvc, lhs_points_to_atoms=natoms, duplicate_lhs_vcs=0))
    result = dict(partial=True, whole_kernel_proved=False, records=records, mutation_rejections=1,
                  limits='Textual address equality only; arrays and opaque predicates are not examined.')
    Path(out).write_text(json.dumps(result, indent=2)+'\n')
    return result

if __name__ == '__main__':
    import sys
    result = run(sys.argv[2:], sys.argv[1])
    print([(r['vcs'], r['lhs_points_to_atoms']) for r in result['records']])
    raise SystemExit(3)
