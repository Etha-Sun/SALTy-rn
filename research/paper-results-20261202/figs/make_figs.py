"""First-draft paper figures from real records (2026-12-02). Run with ../.venv/bin/python make_figs.py"""
import csv, re, os
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.dirname(HERE)
mpl.rcParams.update({
    'font.family': 'serif', 'font.size': 8, 'axes.labelsize': 8, 'xtick.labelsize': 7, 'ytick.labelsize': 7,
    'legend.fontsize': 7, 'axes.spines.top': False, 'axes.spines.right': False, 'axes.linewidth': 0.6,
    'xtick.major.width': 0.6, 'ytick.major.width': 0.6, 'pdf.fonttype': 42, 'savefig.bbox': 'tight',
    'savefig.pad_inches': 0.02, 'legend.frameon': False})
FULL = 5.5
C = {'eq': '#1B2F5B', 'cond': '#56B4E9', 'fix': '#E69F00', 'ref': '#B0B0B0', 'nr': '#FFFFFF'}
CLS = [('orig-equivalent', 'eq', 'Equivalent as is'),
       ('orig-NE + conditional-equiv', 'cond', 'Not equivalent; equivalent under conditions'),
       ('orig-NE + equiv-after-fix', 'fix', 'Not equivalent; equivalent after minimal fix'),
       ('refuted-only', 'ref', 'Not equivalent (difference by design)')]

def cls_of(v):
    for k, c, _ in CLS:
        if v.startswith(k): return c
    return 'nr'

def save(fig, name):
    for ext in ('pdf', 'png'):
        fig.savefig(os.path.join(HERE, f'{name}.{ext}'), dpi=200)
    plt.close(fig)

def num(x):
    try: return float(x)
    except Exception: return None

e1 = list(csv.DictReader(open(os.path.join(R, 'e1-cost/e1-cost.csv'))))
for r in e1:
    r['cls'] = cls_of(r['verdict_class'])
    r['name'] = r['kernel'].replace('-minmax', '')

# ---------- Fig A: outcome overview E1/E2/E3 ----------
def e1_counts():
    return {c: sum(r['cls'] == c for r in e1) for _, c, _ in CLS}
e2 = list(csv.DictReader(open(os.path.join(R, 'e2e3-cost/e2-table.csv'))))
e3 = list(csv.DictReader(open(os.path.join(R, 'e2e3-cost/e3-table.csv'))))
def e2_counts():
    d = {'eq': 0, 'cond': 0, 'fix': 0, 'ref': 0, 'nr': 0}
    for r in e2:
        o = r['outcome']
        if o.startswith('approved'): d['cond'] += 1  # all E2 approvals carry conditions (e2e3-cost README)
        else: d['nr'] += 1
    return d
def e3_counts():
    d = {'eq': 0, 'cond': 0, 'fix': 0, 'ref': 0, 'nr': 0}
    for r in e3:
        o = r['outcome']
        if not o.startswith('approved'): continue
        if 'REFUTED' in o: d['ref'] += 1
        elif re.search(r'fixed|B_fixed|patched|V-0', o): d['fix'] += 1
        elif r['difference_class'].startswith('none'): d['eq'] += 1
        else: d['cond'] += 1
    return d
rows = [('E1  NEON vs optimized RVV', e1_counts()), ('E2  AVX ports to RVV/HVX', e2_counts()),
        ('E3  cross-ISA pairs', e3_counts())]
fig, ax = plt.subplots(figsize=(FULL, 1.35))
for i, (lab, d) in enumerate(rows):
    left = 0
    for key in ['eq', 'cond', 'fix', 'ref', 'nr']:
        n = d.get(key, 0)
        if not n: continue
        ax.barh(i, n, left=left, color=C[key], edgecolor='#333333', linewidth=0.5, height=0.62)
        ax.text(left + n / 2, i, str(n), ha='center', va='center', fontsize=7,
                color='white' if key == 'eq' else 'black')
        left += n
    ax.text(left + 0.4, i, f'n = {left}', va='center', fontsize=7, color='#444444')
ax.set_yticks(range(len(rows)), [r[0] for r in rows]); ax.invert_yaxis()
ax.set_xlabel('Kernels or implementation pairs'); ax.spines['left'].set_visible(False); ax.tick_params(axis='y', length=0)
h = [Patch(facecolor=C[c], edgecolor='#333333', linewidth=0.5, label=l) for _, c, l in CLS] + \
    [Patch(facecolor='white', edgecolor='#333333', linewidth=0.5, label='Not finished / no record')]
ax.legend(handles=h, ncol=3, loc='lower left', bbox_to_anchor=(-0.02, 1.02), columnspacing=1.0, handlelength=1.2)
save(fig, 'figA-outcomes')

# ---------- Fig B: E1 verifier time and agent time per kernel ----------
order = {c: i for i, (_, c, _) in enumerate(CLS)}
rs = sorted(e1, key=lambda r: (order.get(r['cls'], 9), num(r['gate_wall_s']) or 1e9))
fig, (a1, a2) = plt.subplots(2, 1, figsize=(FULL, 3.0), sharex=True, gridspec_kw={'height_ratios': [1.3, 1], 'hspace': 0.12})
x = range(len(rs))
for i, r in zip(x, rs):
    g = num(r['gate_wall_s'])
    if g: a1.bar(i, g / 60, color=C[r['cls']], edgecolor='#333333', linewidth=0.4, width=0.72)
    else: a1.text(i, 6, 'NR', ha='center', va='bottom', fontsize=5.5, rotation=90, color='#555555')
    h_ = num(r['agent_wall_h'])
    if h_ is not None: a2.bar(i, h_, color=C[r['cls']], edgecolor='#333333', linewidth=0.4, width=0.72)
    else: a2.text(i, 0.4, 'shared', ha='center', va='bottom', fontsize=5.5, rotation=90, color='#555555')
a1.set_yscale('log'); a1.set_ylabel('Final proof check\n(min, 32 jobs)')
a1.set_yticks([5, 10, 30, 60, 120, 300], ['5', '10', '30', '60', '120', '300'])
a2.set_yscale('log'); a2.set_ylabel('Agent time (h)')
a2.set_yticks([0.3, 1, 3, 10, 30], ['0.3', '1', '3', '10', '30'])
a2.set_xticks(list(x), [r['name'] for r in rs], rotation=60, ha='right', fontsize=5.8)
for a in (a1, a2): a.grid(axis='y', color='#DDDDDD', linewidth=0.5); a.set_axisbelow(True)
a1.legend(handles=[Patch(facecolor=C[c], edgecolor='#333333', linewidth=0.4, label=l) for _, c, l in CLS],
          ncol=2, loc='lower left', bbox_to_anchor=(0, 1.0), handlelength=1.2)
save(fig, 'figB-e1-cost')

# ---------- Fig C: condition usage matrix (E1) ----------
# Curated groups (curated/e1-classification.csv). C-018 (no in-place call) holds for every kernel: stated in caption.
cur = {}
for c in csv.DictReader(open(os.path.join(R, 'curated/e1-classification.csv'))):
    cur[c['worker']] = c
def key(r):
    w = r['worker_dir'][:3]
    return w + ('i' if 'igemm' in r['kernel'] else 'g') if w == 'c03' else w
for r in e1:
    r['cur'] = cur[key(r)]
cond_cols = [('nan_in', 'No NaN input'), ('nan_all', 'No NaN anywhere'), ('quant', 'Quantization params from init'),
             ('order', 'Ordered bounds (lo <= hi)'), ('overflow', 'No accumulator overflow'),
             ('layout', 'Buffer and stride layout')]
def has(r, k):
    return k in r['cur']['condition_groups'].split(';')
use = [r for r in rs if r['cls'] != 'nr']
fig, ax = plt.subplots(figsize=(FULL, 1.75))
for j, r in enumerate(use):
    for i, (k, _) in enumerate(cond_cols):
        if has(r, k):
            ax.scatter(j, i, s=16, color=C[r['cls']], edgecolor='#333333', linewidth=0.4, zorder=3)
ax.set_yticks(range(len(cond_cols)), [d for k, d in cond_cols]); ax.invert_yaxis()
ax.set_xticks(range(len(use)), [r['name'] for r in use], rotation=60, ha='right', fontsize=5.8)
ax.set_xlim(-0.7, len(use) - 0.3); ax.set_ylim(len(cond_cols) - 0.5, -0.5)
ax.grid(color='#EEEEEE', linewidth=0.5); ax.set_axisbelow(True)
for s in ('left', 'bottom'): ax.spines[s].set_visible(False)
ax.tick_params(length=0)
for i, (k, _) in enumerate(cond_cols):
    ax.text(len(use) - 0.1, i, str(sum(has(r, k) for r in use)), va='center', fontsize=7, color='#444444')
save(fig, 'figC-conditions')

# ---------- Fig E: causes of original non-equivalence (E1), colored by how resolved ----------
from collections import Counter, defaultdict
cnt = defaultdict(Counter)
for r in e1:
    cause = r['cur']['cause']
    if cause: cnt[cause][r['cls']] += 1
causes = sorted(cnt, key=lambda c: sum(cnt[c].values()))
fig, ax = plt.subplots(figsize=(FULL * 0.8, 1.9))
for i, c in enumerate(causes):
    left = 0
    for _, k, _l in CLS[1:]:
        n = cnt[c][k]
        if n:
            ax.barh(i, n, left=left, color=C[k], edgecolor='#333333', linewidth=0.5, height=0.62)
            left += n
    ax.text(left + 0.2, i, str(left), va='center', fontsize=7, color='#444444')
ax.set_yticks(range(len(causes)), causes); ax.tick_params(axis='y', length=0); ax.spines['left'].set_visible(False)
ax.set_xlabel('E1 kernels whose original pair is not equivalent')
ax.legend(handles=[Patch(facecolor=C[k], edgecolor='#333333', linewidth=0.5, label=l) for _, k, l in CLS[1:]],
          loc='lower right', handlelength=1.2)
save(fig, 'figE-causes')

# ---------- Fig D: GEMM generation before/after annotation-only join points ----------
fig, (a1, a2) = plt.subplots(1, 2, figsize=(FULL * 0.62, 1.5), gridspec_kw={'wspace': 0.55})
lab = ['Before', 'After']
a1.bar(lab, [41642 / 3600, 3540 / 3600], color=[C['ref'], C['eq']], edgecolor='#333333', linewidth=0.5, width=0.55)
a1.set_ylabel('QCP generation (h)')
for i, v in enumerate([41642 / 3600, 3540 / 3600]): a1.text(i, v, f'{v:.1f}', ha='center', va='bottom', fontsize=7)
a2.bar(lab, [125, 27.5], color=[C['ref'], C['eq']], edgecolor='#333333', linewidth=0.5, width=0.55)
a2.set_ylabel('Peak memory (GiB)')
for i, v in enumerate([125, 27.5]): a2.text(i, v, f'{v:g}', ha='center', va='bottom', fontsize=7)
save(fig, 'figD-gemm-joins')
print('ok')
