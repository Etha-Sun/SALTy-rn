"""dev: tactic macros shared by prove.py and mkscratch.py"""
RPOS = 'constr:(rows_pre) constr:(isf) constr:(osf)'
MACROS = [
    ('VULN1', 'vuln1 ltac:(vprem0 ' + RPOS + ')'),
    ('VPREM', 'vprem0 ' + RPOS),
    ('VULN', 'vuln0 ltac:(vprem0 ' + RPOS + ')'),
    ('VSOLVE3X', 'vsolve3x ' + RPOS),
    ('VSOLVE3', 'vsolve3 ' + RPOS),
    ('VSOLVE1', 'vsolve1 ' + RPOS),
    ('VSOLVE', 'vsolve0 ' + RPOS),
]


def expand(text):
    for k, v in MACROS:
        text = text.replace(k, v)
    return text
