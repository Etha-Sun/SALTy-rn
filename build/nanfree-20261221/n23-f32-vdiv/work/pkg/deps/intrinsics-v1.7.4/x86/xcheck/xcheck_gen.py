#!/usr/bin/env python3
"""xcheck_gen.py <inventory.json> <outdir> : generate the cross-check Coq files of the x86 unified intrinsic library (v2).

For every contract of every approved package (inventory.json) that has a counterpart in the library, one file
XCL_<lemma>.v is generated; the lemma states that the package's named Coq function equals the library function (on the
package's own preconditions), or (library relation) that the package value is a member of the relation, or (counterexample
lemma xcx_*) that the package value is NOT hardware-possible.  Everything is generated from the contract texts of
inventory.json and the compiled lane libraries of the packages (scratch/orig/<pkg>/...).
Proofs: generic tactic (Xtac.v) unless lib/x86/xcheck/manual/<lemma>.v exists (it replaces everything after the header and
must contain the generated statement verbatim).  Also writes xc_manifest.json (files, kinds, skipped contracts).
"""
import json, os, re, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(WORK, 'tools'))
from ops import OPS, W as WIDTH, IMM_MAX
from mk_orig import PK

inv = json.load(open(sys.argv[1]))
outdir = os.path.abspath(sys.argv[2])
os.makedirs(outdir, exist_ok=True)
MANUAL = os.path.join(HERE, 'manual')
LIB = {o['cname']: o for o in OPS}

# ------------------------------------------------------------------ package / library definition tables
def read_defs(files):
    """files: [(module, path)] -> {name: (module, tokens)}  (Definition / Fixpoint)"""
    tab = {}
    for mod, path in files:
        if not os.path.exists(path):
            continue
        t = open(path).read()
        t = re.sub(r'\(\*.*?\*\)', ' ', t, flags=re.S)
        for s in re.split(r'\.(?=\s|$)', t):
            s = s.strip()
            m = re.match(r'(?:Local\s+)?(?:Definition|Fixpoint)\s+(\w+)', s)
            if m:
                tab.setdefault(m.group(1), (mod, set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", s[m.end():]))))
    return tab

PKDEFS = {}
PKMODS = {}
for pk, (root, files) in PK.items():
    ORIGBASE = os.environ.get('W30_ORIG', os.path.join(WORK, 'scratch', 'orig'))
    fl = [(ns + '.' + f, os.path.join(ORIGBASE, pk, ns, f + '.v')) for src, ns, f in files]
    PKDEFS[pk] = read_defs(fl)
    PKMODS[pk] = [(ns, f) for src, ns, f in files]
LIBDEFS = read_defs([('X86Lib.X86Base', os.path.join(WORK, 'lib', 'x86', 'X86Base.v')), ('X86Lib.X86Lib', os.path.join(WORK, 'lib', 'x86', 'X86Lib.v'))])

# names that are NOT unfolded (kept as folded constants; the proofs use lemmas about them)
KEEP_PK = {'agen_': 0}
KEEP_LIB = set()


def closure(tab, roots, keep=()):
    seen = []
    q = list(roots)
    while q:
        n = q.pop(0)
        if n in seen or n not in tab or n in keep:
            continue
        seen.append(n)
        for t in tab[n][1]:
            if t in tab and t not in seen:
                q.append(t)
    return seen


def qual(tab, names):
    return [tab[n][0] + '.' + n for n in names]


# ------------------------------------------------------------------ small text helpers
def split_top(s, sep=','):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '([': d += 1
        if ch in ')]': d -= 1
        if ch == sep and d == 0:
            out.append(cur); cur = ''
        else:
            cur += ch
    out.append(cur)
    return [x.strip() for x in out]


def atom(a):
    return a if re.fullmatch(r"[\w.']+", a) or (a.startswith('(') and a.endswith(')') and split_top(a[1:-1], ' ') and True and balanced(a)) else '(%s)' % a


def balanced(a):
    d = 0
    for i, ch in enumerate(a):
        if ch == '(': d += 1
        if ch == ')':
            d -= 1
            if d == 0 and i != len(a) - 1: return False
    return d == 0


def coqify(e, pk):
    """C-ish contract expression -> Coq expression (package function names qualified)."""
    e = e.replace('@pre', '')
    for _ in range(8):
        e2 = re.sub(r'\b([A-Za-z_]\w*)\(([^()]*)\)', lambda m: '(%s %s)' % (m.group(1), ' '.join(atom(x) for x in split_top(m.group(2)))) if m.group(2).strip() else m.group(1), e)
        if e2 == e: break
        e = e2
    e = e.replace('&&', '/\\').replace('==', '=').replace('!=', '<>').replace('%', ' mod ')
    e = re.sub(r'\(size_t\)', '', e)
    tab = PKDEFS[pk]
    e = re.sub(r"\b([A-Za-z_][A-Za-z0-9_']*)\b", lambda m: (tab[m.group(1)][0] + '.' + m.group(1)) if m.group(1) in tab else m.group(1), e)
    return e


def parse_params(ps):
    res = []
    for p in split_top(ps):
        m = re.match(r'(.*?)(\w+)\s*$', p.strip())
        res.append((m.group(1).strip(), m.group(2)))
    return res


def split_conj(req):
    """split a Require / Ensure string into (pure conjuncts, spatial atoms)"""
    pure, spat = [], []
    for chunk in split_top(req, '*') if False else re.split(r'\s\*\s', req):
        for c in re.split(r'\s&&\s', chunk):
            c = c.strip()
            if not c or c == 'emp': continue
            (spat if '::' in c else pure).append(c)
    return pure, spat


def parse_contract(ctr):
    m = re.match(r'/\*@\s*(?:With (.*?))?\s*Require (.*?) Ensure (.*) \*/$', ctr, flags=re.S)
    if not m: return None
    binders = re.findall(r'\((\w+)\s*:\s*([^)]*?)\)', m.group(1) or '')
    return binders, m.group(2), m.group(3)


# ------------------------------------------------------------------ configuration of the statements
IMPORT_EXTRA = {}
# counterexample witnesses: (pk, cname) -> lane values of the operands (first, second, third)  (all lanes equal)
NAN_Q = 2143289344       # 0x7FC00000
NAN_S = 2139095041       # 0x7F800001
CEX = {}
for k in [('W10', '_mm256_add_ps'), ('W10', '_mm256_sub_ps'), ('W10', '_mm256_mul_ps'), ('W10', '_mm256_div_ps'),
          ('W27', '_mm256_mul_ps'), ('W27', '_mm_mul_ps'), ('W27', '_mm_add_ps'), ('W27', '_mm_sub_ps'),
          ('W07', '_mm256_add_ps'), ('W07', '_mm256_mul_ps'), ('W08', '_mm_add_ps'), ('W08', '_mm_sub_ps'), ('W08', '_mm_mul_ps'),
          ('W09', '_mm256_sub_ps'), ('W09', '_mm256_mul_ps'), ('W27', '_mm256_fmadd_ps'), ('W27', '_mm256_fnmadd_ps')]:
    CEX[k] = (0, NAN_Q, 0)
for k in [('W09', '_mm256_fmadd_ps'), ('W09', '_mm256_fmsub_ps')]:
    CEX[k] = (0, 0, NAN_S)
# statements that additionally need the library's own precondition on the immediate (0 <= imm < IMM_MAX) as hypothesis
NEED_LP = set()
if os.path.exists(os.path.join(HERE, 'need_lp.json')):
    NEED_LP = set(tuple(x) for x in json.load(open(os.path.join(HERE, 'need_lp.json'))))
# library operations whose package-side statement is a membership in the library relation (instead of equality)
MEMBER = True


def lemma_id(pk, key, cname):
    ident = '%s_%s' % (pk, cname.lstrip('_'))
    if key != pk:
        ident += '_' + re.sub(r'\W', '_', key.split(':')[1].split('/')[-1])
    return ident


# ------------------------------------------------------------------ register-level contracts
def reg_spec(pk, key, cname, e, o):
    c = parse_contract(e['contract'])
    if not c: return None, 'unparsable contract'
    binders, req, ens = c
    params = parse_params(e['params'])
    if o['ret'] in WIDTH: params = params[1:]
    pnames = [p[1] for p in params]
    ptypes = [p[0] for p in params]
    is64 = 'UInt64Array' in req
    pure_req, spat_req = split_conj(req)
    regvar = {}
    for s in spat_req:
        m = re.match(r'U(Int|Int64)Array::full\((\w+)->s, (\d+), (\w+)\)', s)
        if m: regvar[m.group(2)] = (m.group(4), int(m.group(3)))
    bnames = [b[0] for b in binders]
    CALL = r'((?:\w+)\((?:[^()]|\([^()]*\))*\)|\w+)'
    exists_form = ens.startswith('exists (R')
    if exists_form:
        mm = re.match(r'exists \(R : list Z\), (\w+)\(([^()]*)\) &&', ens)
        if not mm: return None, 'unparsed exists form'
        pkrel, relargs = mm.group(1), split_top(mm.group(2))
    else:
        if o['ret'] in WIDTH:
            mm = re.search(r'qcp_r@pre->s, \d+, ' + CALL + r'\)', ens)
        elif o['ret'] == 'int':
            mm = re.search(r'__return == ' + CALL, ens)
        else:
            mm = re.search(r'bits32\(__return\) == ' + CALL, ens)
        if not mm: return None, 'no named-function call in Ensure'
        call = mm.group(1)
    if o['cls'] == 'ex':
        # exists T ... app(f(X), T)
        m2 = re.search(r'app\((\w+)\(([^()]*)\), T\)', ens)
        if not m2: return None, 'unparsed ex form'
        pf, pargs = m2.group(1), split_top(m2.group(2))
    elif exists_form:
        pf, pargs = pkrel, relargs
    else:
        mc = re.match(r'(\w+)\((.*)\)$', call)
        if mc:
            pf, pargs = mc.group(1), split_top(mc.group(2)) if mc.group(2).strip() else []
        else:
            pf, pargs = call, []
    if any('Znth' in a for a in pargs):
        pass   # handled by coqify (Znth(0, X, 0) -> (Znth 0 X 0))
    identity = (pf in bnames and not pargs)
    scal = {}
    pargs_c = []
    for a in pargs:
        if a.endswith('@pre') and re.fullmatch(r'\w+', a[:-4]) and a[:-4] in pnames:
            scal[a[:-4]] = ptypes[pnames.index(a[:-4])]
            pargs_c.append(a[:-4])
        else:
            pargs_c.append(coqify(a, pk))
            for pn in pnames:
                if re.search(r'\b%s\b' % pn, a) and pn not in regvar and pn not in scal:
                    scal[pn] = ptypes[pnames.index(pn)]
    consts = dict(re.findall(r'\b(\w+) == (-?\d+)\b', ' && '.join(pure_req)))
    # library arguments
    largs = []
    for j, p in enumerate(o['params']):
        pn = pnames[j] if j < len(pnames) else None
        if p in WIDTH:
            if pn not in regvar: return None, 'register %s not bound' % pn
            largs.append('(X86Lib.X86Lib.split64 %s)' % regvar[pn][0] if is64 else regvar[pn][0])
        else:
            if pn in scal: largs.append(pn)
            elif pn in consts: largs.append(consts[pn])
            else: return None, 'scalar %s has no value' % pn
    qv = ['(%s : %s)' % (v, t.strip()) for v, t in binders]
    for pn, t in scal.items():
        if pn not in bnames:
            qv.append('(%s : %s)' % (pn, 'fp32' if t.strip() == 'float' else 'Z'))
    hyps = []
    for pn, (var, w) in regvar.items():
        if var in bnames:
            hyps += ['Zlength %s = %d' % (var, w), ('X86Lib.Xtac.lanes64_ok %s' if is64 else 'X86Lib.Xtac.lanes_ok %s') % var]
    pure = []
    for c_ in pure_req:
        ids = set(re.findall(r'[A-Za-z_]\w*', coqify(c_, pk)))
        raw = set(re.findall(r'[A-Za-z_]\w*', c_.replace('@pre', '')))
        if raw <= (set(scal) | set(bnames)) and raw and not re.search(r'\b(pointer_offset|sizeof)\b', c_):
            if any(x in pnames and 'int' not in ptypes[pnames.index(x)] and 'char' not in ptypes[pnames.index(x)] and 'short' not in ptypes[pnames.index(x)] for x in raw & set(pnames)):
                continue
            pure.append(coqify(c_, pk))
    lp = None
    scalar_imm = [pn for pn in scal if pn in pnames and j_is_imm(o, pnames, pn)]
    if scalar_imm and (pk, cname) in NEED_LP:
        lp = '0 <= %s < %d' % (scalar_imm[0], IMM_MAX.get(cname, 256))
    libfn = 'X86Lib.X86Lib.x86' + cname
    libcall = '%s %s' % (libfn, ' '.join(largs)) if largs else libfn
    pkf = PKDEFS[pk][pf][0] + '.' + pf if pf in PKDEFS[pk] else pf
    pkcall = '%s %s' % (pkf, ' '.join(atom(a) for a in pargs_c)) if pargs_c else pkf
    if is64 and o['ret'] in WIDTH:
        pkcall = 'X86Lib.X86Lib.split64 (%s)' % pkcall
    roots = [pf] + [n for n in e['named']]
    return dict(kind='reg', pk=pk, key=key, cname=cname, op=o, qv=qv, hyps=hyps, pure=pure, lp=lp, libcall=libcall, pkcall=pkcall, pf=pf,
                roots=roots, regs=[regvar[pn][0] for pn in regvar], rel=(o['cls'] == 'rel'), exists_form=exists_form, ex=(o['cls'] == 'ex'),
                is64=is64, ret=o['ret'], w=WIDTH.get(o['ret'], 0), largs=largs, pkargs=pargs_c, scal=list(scal), identity=identity,
                libregs=[l for l in largs]), None


def j_is_imm(o, pnames, pn):
    i = pnames.index(pn)
    return i < len(o['params']) and o['params'][i] == 'imm'


# ------------------------------------------------------------------ memory-class contracts
ARR = {'Float': ('fp32', None), 'Char': ('Z', 's'), 'UChar': ('Z', 'u'), 'Int': ('Z', 'i'), 'UInt': ('Z', 'ui')}
MEM_LOAD = {'_mm256_loadu_ps': ('X86Lib.X86Lib.x86_loadu_ps8', 'f'), '_mm256_load_ps': ('X86Lib.X86Lib.x86_loadu_ps8', 'f'),
            '_mm_loadu_ps': ('X86Lib.X86Lib.x86_loadu_ps4', 'f'), '_mm_loadl_pi': ('X86Lib.X86Lib.x86_mm_loadl_pi', 'f'),
            '_mm256_maskload_ps': ('X86Lib.X86Lib.x86_mm256_maskload_ps', 'f'),
            '_mm256_loadu_si256': ('X86Lib.X86Lib.x86_mm256_loadu_si256_', 'i'),
            '_mm_loadu_si128': ('X86Lib.X86Lib.x86_mm_loadu_si128_b', 'b'), '_mm_load_si128': ('X86Lib.X86Lib.x86_mm_loadu_si128_b', 'b'),
            '_mm_loadl_epi64': ('X86Lib.X86Lib.x86_mm_loadl_epi64_b', 'b'), '_mm_loadu_si64': ('X86Lib.X86Lib.x86_mm_loadl_epi64_b', 'b')}
MEM_STORE = {'_mm256_storeu_ps': 8, '_mm_storeu_ps': 4, '_mm_storel_pi': 2, '_mm_store_ss': 1, '_mm256_storeu_si256': 32, '_mm_storeu_si128': 16,
             '_mm_storel_epi64': 8, '_mm_storeu_si64': 8, '_mm_storeu_si32': 4, '_mm_storeu_si16': 2}


def mem_spec(pk, key, cname, e):
    """memory-class contract (load / store).  The statement is made at the function level: the package function vs the
    library function, hypotheses = the package's pure preconditions + the length/range facts of its array predicates."""
    c = parse_contract(e['contract'])
    if not c: return None, 'unparsable contract'
    binders, req, ens = c
    params = parse_params(e['params'])
    pnames = [p[1] for p in params]
    ptypes = [p[0] for p in params]
    pure_req, spat_req = split_conj(req)
    bnames = [b[0] for b in binders]
    is64 = 'UInt64Array' in req or 'UInt64Array' in ens
    ids = lemma_id(pk, key, cname)
    qv = ['(%s : %s)' % (v, t.strip()) for v, t in binders]
    hyps = []
    arrays = {}       # variable -> (kind, size expr)
    for s in spat_req:
        m = re.match(r'(Float|Char|UChar|Int|In?Float|UInt64|UInt)Array::full\((.+), ([^,]+), (\w+)\)$', s)
        if m:
            kind, ptr, n, var = m.group(1), m.group(2), m.group(3), m.group(4)
            if '->s' in ptr:
                if kind in ('UInt', 'UInt64'):
                    w = int(n)
                    hyps += ['Zlength %s = %s' % (var, n), 'X86Lib.Xtac.lanes%s_ok %s' % ('64' if kind == 'UInt64' else '', var)]
                continue
            kind = kind.replace('InFloat', 'Float')
            arrays[var] = (kind, n)
            hyps.append('Zlength %s = %s' % (var, coqify(n, pk)))
            if kind in ('Char', 'UChar', 'Int'):
                hyps.append('X86Lib.Xtac.%s_ok %s' % ({'Char': 'bs', 'UChar': 'bu', 'Int': 'i32'}[kind], var))
    # byte-offset form of W08 ((size_t)a0 - b) -> a variable d
    d_form = any('(size_t)' in x for x in pure_req)
    pure = []
    for c_ in pure_req:
        t = c_
        if d_form:
            t = t.replace('((size_t)a0 - b)', 'd').replace('((size_t)a0@pre - b)', 'd')
        raw = set(re.findall(r'[A-Za-z_]\w*', t.replace('@pre', '')))
        if re.search(r'\b(pointer_offset|sizeof)\b', t): continue
        if any(x in pnames for x in raw): continue          # mentions a pointer parameter (equation of pointers / alignment)
        if raw <= set(bnames) | {'d', 'M'} or (raw <= set(bnames) | {'d'}):
            pure.append(coqify(t, pk))
    if d_form:
        qv.append('(d : Z)')
    return dict(kind='mem', pk=pk, key=key, cname=cname, qv=qv, hyps=hyps, pure=pure, arrays=arrays, req=req, ens=ens, params=params, binders=binders,
                d_form=d_form, is64=is64, id=ids), None


# ------------------------------------------------------------------ memory statements
def mem_stmt(sp):
    """returns (stmt-text pieces) for a memory-class spec: lhs, rhs, extra lemmas"""
    pk, cname, key = sp['pk'], sp['cname'], sp['key']
    ens, req = sp['ens'], sp['req']
    pure_e, spat_e = split_conj(ens)
    memres = None
    for s_ in spat_e:
        m = re.match(r'(\w*)Array::full\((.+?), ([^,]+), (.*)\)$', s_)
        if m and '->s' not in m.group(2):
            memres = ('mem', m.group(1), m.group(2), m.group(3), m.group(4))
        elif m and 'qcp_r' in m.group(2):
            memres = ('reg', m.group(1), m.group(2), m.group(3), m.group(4))
    if memres is None:
        return None, 'no memory/register result atom'
    _, kindname, ptr, n, call = memres
    call = call.strip()
    if call.startswith('ib_write('):
        call = re.search(r'(sse_\w+_vals\(\w+\))', call).group(1)
    mc = re.match(r'(\w+)\((.*)\)$', call)
    if mc:
        pf, pargs = mc.group(1), split_top(mc.group(2))
    else:
        pf, pargs = call, []
    if sp['d_form']:
        pargs = [a.replace('((size_t)a0@pre - b)', 'd').replace('((size_t)a0 - b)', 'd') for a in pargs]
    pargs_c = [coqify(a, pk) for a in pargs]
    pkf = PKDEFS[pk][pf][0] + '.' + pf if pf in PKDEFS[pk] else pf
    pkcall = '%s %s' % (pkf, ' '.join(atom(a) for a in pargs_c)) if pargs_c else pkf
    is64 = sp['is64']
    arrays = sp['arrays']
    if cname in MEM_LOAD:
        lf, cl = MEM_LOAD[cname]
        if cname == '_mm256_loadu_si256':
            kinds = set(k for k, _ in arrays.values())
            lf += 'i32' if 'Int' in kinds else 'b'
        if cname in ('_mm256_maskload_ps', '_mm_loadl_pi') or len(pargs_c) == 1:
            largs = pargs_c + ['0']
        else:
            largs = pargs_c
        libcall = '%s %s' % (lf, ' '.join(atom(a) for a in largs))
        if is64:
            pkcall = 'X86Lib.X86Lib.split64 (%s)' % pkcall
        roots = [pf]
        libroots = [lf.split('.')[-1]]
        return dict(lhs=pkcall, rhs=libcall, roots=roots, libroots=libroots, pf=pf, pargs=pargs_c, largs=largs, kind='load'), None
    else:
        nn = MEM_STORE[cname]
        regvars = re.findall(r'U(?:Int|Int64)Array::full\(\w+->s, \d+, (\w+)\)', req)
        V = regvars[0]
        if is64: V = '(X86Lib.X86Lib.split64 %s)' % V
        kinds = set(re.findall(r'\b(Float|Char|UChar)Array', req + ' ' + ens))
        if 'Float' in kinds or 'InFloat' in req or 'OutFloat' in req or cname in ('_mm256_storeu_ps', '_mm_storeu_ps', '_mm_storel_pi', '_mm_store_ss'):
            libcall = 'X86Lib.X86Lib.x86_store_ps %s %d' % (V, nn)
        elif 'UChar' in kinds:
            libcall = 'X86Lib.X86Lib.x86_store_bytes_u %s %d' % (V, nn)
        else:
            libcall = 'X86Lib.X86Lib.x86_store_bytes_s %s %d' % (V, nn)
        return dict(lhs=pkcall, rhs=libcall, roots=[pf], libroots=[libcall.split()[0].split('.')[-1]], pf=pf, pargs=pargs_c, largs=[], kind='store'), None


# ------------------------------------------------------------------ emit
CPY = {'qcp_copy___m128': 4, 'qcp_copy___m256': 8, 'qcp_copy___m128i': 4, 'qcp_copy___m256i': 8}


def norm_ctr(t):
    t = re.sub(r'\s+', ' ', t.strip())
    return t


def lib_copy_contract(cname):
    n = CPY[cname]
    return '/*@ With (V : list Z) Require UIntArray::undef_full(dst->s, %d) * UIntArray::full(src->s, %d, V) Ensure UIntArray::full(src@pre->s, %d, V) * UIntArray::full(dst@pre->s, %d, V) */' % (n, n, n, n)


def header(pk):
    L = ['(* GENERATED by lib/x86/xcheck/xcheck_gen.py (package %s vs the unified x86 library).  Do not edit; manual proofs live in lib/x86/xcheck/manual/. *)' % pk,
         'From Coq Require Import ZArith List Lia Bool.', 'From AUXLib Require Import ListLib.', 'From SimpleC.SL Require Import FloatLib.']
    for ns, f in PKMODS[pk]:
        L.append('From %s Require %s.' % (ns, f))
    L += ['Require X86Lib.X86Base. Require X86Lib.X86Lib. From X86Lib Require Import Xtac XFloat XLane.', 'Import ListNotations.', 'Local Open Scope Z_scope.', '']
    return '\n'.join(L) + '\n'


def unf_names(pk, roots, libroots, is64=False):
    pkn = closure(PKDEFS[pk], roots)
    lbn = closure(LIBDEFS, libroots + (['split64'] if is64 else []))
    return qual(PKDEFS[pk], pkn) + qual(LIBDEFS, lbn)


STD = 'Proof. intros; xdestr; cbv beta delta [%s]; xcomp; xclose. Qed.'


def emit_reg(sp):
    pk, cname = sp['pk'], sp['cname']
    ident = lemma_id(pk, sp['key'], cname)
    hyp = sp['hyps'] + sp['pure']
    if sp['lp']: hyp.append(sp['lp'])
    hs = ' -> '.join(hyp + ['']) if hyp else ''
    qv = ' '.join(sp['qv'])
    forall = 'forall %s, ' % qv if qv else ''
    libroots = [sp['libcall'].split()[0].split('.')[-1]]
    unf = ' '.join(unf_names(pk, sp['roots'], libroots, sp['is64']))
    cxk = CEX.get((pk, cname))
    if cxk is not None:
        regs = sp['regs']
        w = sp['w'] or 8
        ws = ['(repeat %d %d)' % (cxk[i], w) for i in range(3)]
        sub = lambda s_: re.sub(r'\b(%s)\b' % '|'.join(re.escape(r) for r in regs), lambda m_: ws[regs.index(m_.group(1))], s_)
        if sp['rel']:
            rel = 'X86Lib.X86Lib.R%s %s (%s)' % (cname, ' '.join(sub(r) for r in regs), sub(sp['pkcall']))
            stmt = 'Lemma xcx_%s : ~ %s.' % (ident, rel)
            proof = 'Proof. intros [_ H]. specialize (H 0 ltac:(lia)). vm_compute in H. first [discriminate | (destruct H as [H|H]; discriminate)]. Qed.'
            kind = 'cex-rel'
        else:
            stmt = 'Lemma xcx_%s : Znth 0 (%s) 0 <> Znth 0 (%s) 0.' % (ident, sub(sp['pkcall']), sub(sp['libcall']))
            proof = 'Proof. vm_compute. intro H. discriminate H. Qed.'
            kind = 'cex-eq'
        return dict(lemma='xcx_' + ident, stmt=stmt, proof=proof, kind=kind, pk=pk, cname=cname, key=sp['key'], extra=[], witness=cxk)
    if sp['exists_form']:
        regs = sp['regs']
        rel = 'X86Lib.X86Lib.R%s %s R' % (cname, ' '.join(regs))
        concl = sp['pkcall'] if sp['pkcall'].split()[-1] == 'R' else (sp['pkcall'] + ' R')
        stmt = 'Lemma xc_%s : %sforall R : list Z, %s%s -> %s.' % (ident, forall, hs, rel, concl)
        proof = 'Proof. (* XPROOF *) Admitted.'
        return dict(lemma='xc_' + ident, stmt=stmt, proof=proof, kind='rel-in', pk=pk, cname=cname, key=sp['key'], extra=[])
    if sp['rel']:
        rel = 'X86Lib.X86Lib.R%s %s (%s)' % (cname, ' '.join(sp['regs']), sp['pkcall'])
        stmt = 'Lemma xc_%s : %s%s%s.' % (ident, forall, hs, rel)
        kind = 'member'
    elif sp['ex']:
        stmt = 'Lemma xc_%s : %s%s%s = %s.' % (ident, forall, hs, sp['pkcall'], sp['libcall'])
        kind = 'eq-ex'
    else:
        stmt = 'Lemma xc_%s : %s%s%s = %s.' % (ident, forall, hs, sp['pkcall'], sp['libcall'])
        kind = 'eq'
    proof = STD % unf
    return dict(lemma='xc_' + ident, stmt=stmt, proof=proof, kind=kind, pk=pk, cname=cname, key=sp['key'], extra=[])


def emit_mem(sp):
    pk, cname = sp['pk'], sp['cname']
    ident = lemma_id(pk, sp['key'], cname)
    ms, why = mem_stmt(sp)
    if ms is None: return None, why
    hyp = []
    for h in sp['hyps'] + sp['pure']:
        if h not in hyp: hyp.append(h)
    hs = ' -> '.join(hyp + ['']) if hyp else ''
    qv = ' '.join(sp['qv'])
    forall = 'forall %s, ' % qv if qv else ''
    unf = ' '.join(unf_names(pk, ms['roots'], ms['libroots'], sp['is64']))
    stmt = 'Lemma xc_%s : %s%s%s = %s.' % (ident, forall, hs, ms['lhs'], ms['rhs'])
    proof = STD % unf
    return dict(lemma='xc_' + ident, stmt=stmt, proof=proof, kind='mem-' + ms['kind'], pk=pk, cname=cname, key=sp['key'], extra=[]), None


def assemble(it, per_pk, manifest):
    pk = it['pk']
    hdr = header(pk)
    body = it['stmt'] + '\n' + it['proof'] + '\n'
    for x in it['extra']:
        body += x + '\n'
    mp = os.path.join(MANUAL, it['lemma'] + '.v')
    status = 'auto'
    if os.path.exists(mp):
        txt = open(mp).read()
        if it['stmt'] not in txt:
            print('ERROR: manual file %s does not contain the generated statement verbatim' % mp)
            sys.exit(2)
        body = txt
        status = 'manual'
    fn = 'XCL_%s.v' % it['lemma']
    open(os.path.join(outdir, fn), 'w').write(hdr + body)
    manifest['files'].append(dict(pk=pk, file=fn, lemma=it['lemma'], kind=it['kind'], cname=it['cname'], key=it['key'], status=status))


def main():
    items = []
    skipped = []
    for cname, ents in sorted(inv['functions'].items()):
        for key, e in ents.items():
            pk = key.split(':')[0]
            base = cname.replace('qcpo_', '', 1)
            o = LIB.get(base)
            if cname in CPY:
                items.append(dict(kind='copy', pk=pk, key=key, cname=cname, e=e))
            elif cname == 'qcp_assert' or cname.startswith('unaligned_store'):
                skipped.append((pk, cname, 'not an intrinsic (assert marker / XNNPACK C helper): out of library scope'))
            elif base in MEM_LOAD or base in MEM_STORE:
                sp, why = mem_spec(pk, key, base, e)
                if sp is None: skipped.append((pk, cname, why))
                else: items.append(sp)
            elif o is not None and base != '_mm_undefined_ps':
                sp, why = reg_spec(pk, key, base, e, o)
                if sp is None: skipped.append((pk, cname, why))
                else: items.append(sp)
            elif base == '_mm_undefined_ps':
                items.append(dict(kind='undef', pk=pk, key=key, cname=base, e=e))
            else:
                skipped.append((pk, cname, 'no library counterpart'))
    return items, skipped


if __name__ == '__main__':
    items, skipped = main()
    manifest = dict(files=[], skipped=[], copies=[])
    for sp in items:
        k = sp['kind']
        if k == 'reg':
            assemble(emit_reg(sp), None, manifest)
        elif k == 'mem':
            it, why = emit_mem(sp)
            if it is None: skipped.append((sp['pk'], sp['cname'], why))
            else: assemble(it, None, manifest)
        elif k == 'copy':
            pc = norm_ctr(sp['e']['contract'])
            lc = norm_ctr(lib_copy_contract(sp['cname']))
            parts = lambda t: sorted(re.split(r'\s\*\s', re.sub(r'.*Require (.*) \*/', r'\1', t.replace(' Ensure ', ' * '))))
            same = pc == lc or sorted(re.split(r'\s\*\s', re.sub(r'.*Require ', '', pc.replace(' Ensure ', ' * ')).replace(' */', ''))) == sorted(re.split(r'\s\*\s', re.sub(r'.*Require ', '', lc.replace(' Ensure ', ' * ')).replace(' */', '')))
            manifest['copies'].append(dict(pk=sp['pk'], key=sp['key'], cname=sp['cname'], identical=pc == lc, same_up_to_order=bool(same), contract=sp['e']['contract']))
        elif k == 'undef':
            manifest['copies'].append(dict(pk=sp['pk'], key=sp['key'], cname=sp['cname'], identical=True, same_up_to_order=True, contract=sp['e']['contract'], undef=True))
    manifest['skipped'] = skipped
    json.dump(manifest, open(os.path.join(outdir, 'xc_manifest.json'), 'w'), indent=1)
    print(collections.Counter(f['kind'] for f in manifest['files']), 'copies', len(manifest['copies']), 'skipped', len(skipped))
    for s_ in skipped: print('  skipped', s_)
