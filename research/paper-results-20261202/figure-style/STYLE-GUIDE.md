# Vekto figure/table style guide (ECOOP, LIPIcs)

Date: 2026-12-02. Files: `vekto-lipics.mplstyle`, `demo.py`.

## 0. Evidence limits (read first)

- The sandbox had no PDF text/image tools and `pip install` was refused, so I could not render figures. The catalogue below comes from captions and text in arXiv HTML and web search results. It is reliable for what each figure shows and its chart type where stated.
- Colors, fonts and exact panel layouts of the reference papers are NOT verified. Items marked (unverified) are recollection or inference; look at the PDFs before copying a look.
- matplotlib is not installed, so `demo.py` was syntax-checked but NOT run. No PDF/PNG demo outputs exist. Run `python3 demo.py` where matplotlib is available.
- The MetaLift (ECOOP 2023) PDF was not readable as text. Only its outline is known: Sec. 4.1 Spark, 4.2 Domino, 4.3 Vector Operations.
- C2TACO is not an Alvin Cheung paper and not on arXiv (GPCE 2023, Magalhaes et al.), so it was dropped. Its numbers appear in the LLMLift comparison.

## 1. ECOOP / LIPIcs constraints

- ECOOP 2026 research papers: no page limit at submission; camera-ready at most 25 pages in LIPIcs format, excluding references. Same limit in the 2024 call. Double-anonymous review. Tracks: Research, Replication, Experience, Pearls/Brave New Ideas. Source: https://2026.ecoop.org/track/ecoop-2026-technical-papers (check the page for the 2027 call before submitting).
- LIPIcs (lipics-v2021): `\textwidth` = 140 mm (5.51 in), `\textheight` = 222 mm, single column. Do not change spacing. Source: https://submission.dagstuhl.de/styles/instructions/lipics (via search summary; the PDF itself was unreadable).
- Figures: vector strongly preferred, otherwise at least 300 dpi. No text-wrapped floats. Size relative to `\textwidth`.
- Color: sRGB only (CMYK is not allowed for PDF/A). Embedded PDF figures must be self-contained with all fonts embedded. Guidelines advise against color alone to emphasize text; use bold/emph/dashed boxes.
- Consequence for us: single column, so "full width" = 5.5 in, "half" = 2.7 in. Body font is Libertinus-like serif at 10 pt; figure text at 7-8 pt (at least 6.5 pt) when placed at 1:1.

## 2. Reference catalogue

| Paper | Evidence | Figures/tables and what to imitate |
|---|---|---|
| Tenspiler, ECOOP 2024, https://arxiv.org/abs/2404.18249 | arXiv HTML | 15 figures, no tables. Fig 3 overview block diagram (3 phases). Fig 8 (a-j) synthesis time per benchmark suite, one panel per suite. Fig 9 / Fig 10 (a-j) kernel / end-to-end speedup over gcc -O3 baseline, per-suite panels with a shared legend. Fig 12 (a-j) ablation with/without tree optimization. Fig 15 time vs expression depth. Chart type for 8-12 is not stated in the text (likely bars, unverified). Best model for F2/F3: per-suite small multiples, shared legend, same axes across panels. |
| LLMLift ("Verified Code Transpilation with LLMs", NeurIPS 2024), https://arxiv.org/abs/2406.03003 | arXiv HTML | Fig 2 framework diagram. Table 1: accuracy, tools as rows and benchmark suites as columns (C2TACO 91.6%, 90%, 92.8% in some suites, LLMLift 100%). Figs 9-10: rejected LLM outputs as code listings, split by reason (syntactic vs semantic). Model for our counterexample-class table and outcome matrix. |
| LLM-Vectorizer (CGO 2025), https://arxiv.org/abs/2406.04693 | arXiv HTML | Closest topic match (SIMD plus verification). Fig 1(c) speedup chart for one motivating example. Fig 5 pass@k line chart. Fig 6 grouped bars of per-test speedup vs GCC/Clang/ICC, baseline 1.0. Table 2 outcome counts (Plausible / Not equivalent / Cannot compile) by k. Table 3 counts per equivalence technique (Total/Equiv/Not equiv/Inconclusive) with an "All" row. Model for F2 and for the outcome table. Its cost is prose only; we should do better with F3. |
| Katara (OOPSLA 2022), https://arxiv.org/abs/2205.12425 | PDF unreadable | Not catalogued. Do not cite as a model until read. |
| Casper (SIGMOD 2018), Dexter (SIGGRAPH Asia 2019) | search snippets only | Reported aggregate speedups (3.3x average; 7.03x Intel / 4.52x ARM median). Figures not seen. |
| Alive2 (PLDI 2021), https://users.cs.utah.edu/~regehr/alive2-pldi21.pdf | snippets | Fig 6 effect of unroll factor; Fig 7 single-file benchmark results; selected bug write-ups (vector bug example). Model for counterexample write-ups. |
| Translation validation for AArch64 backend (arm-tv, https://dl.acm.org/doi/pdf/10.1145/3763147) | snippets | Figs 4-5: CDFs of completion times before/after optimization. Model for verification-time distribution. |
| Isaria (ASPLOS 2024, https://jamesbornholt.com/papers/isaria-asplos24.pdf); Diospyros (ASPLOS 2021) | snippets only | Per-kernel speedup vs vendor/auto-vectorized baselines plus compile-time comparison; Diospyros Fig 1 is a per-kernel speedup figure. Not read in detail. |
| MetaLift (ECOOP 2023, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2023.38) | outline only | Case studies Spark, Domino, vector operations. Figures not read. Read this PDF first: it is the exact venue/template. |
| Hydride (ASPLOS 2024, https://hydride.cs.illinois.edu/files/2024/05/Hydride.pdf), VeGen, other ECOOP 2023-25 papers | not read | Candidates only. I did not identify specific "clean-figure" ECOOP papers; do this visually. |

## 3. Per-figure recommendations

Palette (sRGB, Okabe-Ito based, ordered light to dark so grayscale still separates; luminance approx 200 / 162 / 106 / 50):

| Role | Hex |
|---|---|
| baseline | `#C8C8C8` |
| RVV admitted (unfixed) | `#E69F00` |
| RVV fixed / verified | `#009E73` |
| optimized (NEON/ARM) | `#1B2F5B` |
| extra: LLM tokens | `#56B4E9` |
| extra: counterexample accent | `#CC79A7` |

Green and orange are close in gray luminance to neighbors, so ALWAYS add hatches (`//` admitted, `xx` fixed, `..` third stack part) and direct labels. Test by converting the PDF to grayscale.

Fonts: serif matching the LIPIcs body (Libertinus/Linux Libertine, DejaVu Serif fallback); sizes: axis labels 8 pt, ticks and legend 7 pt, annotations at least 6 pt. `pdf.fonttype 42` embeds TrueType, satisfying the embedded-fonts rule. Print the figure at 1:1: set figsize to the final width, never rescale in LaTeX by more than a few percent.

- F1 method overview: draw as vector (TikZ, or Inkscape/draw.io export to PDF). Full width (5.5 in), height at most 2.2 in, left-to-right pipeline in 3-4 boxes (as Tenspiler Fig 3, LLMLift Fig 2): C kernels A and B, annotation/spec, QCP+Coq check, verdict (proved / counterexample). Fill with at most 3 light tints plus black outlines; dashed box for the trusted base; no color-only meaning. Avoid screenshots, shadows, gradients, text below 7 pt.
- F2 performance bars: grouped bars, 4 series (baseline, optimized, RVV admitted, RVV fixed), speedup over baseline on a log y axis with a solid line at 1x (cf. LLM-Vectorizer Fig 6, Tenspiler Fig 9). Full width, about 2.0 in high. Kernels on x, rotated 45 degrees, or sorted by speedup; group by ISA family with thin vertical separators if there are more than about 20 kernels, else use Tenspiler-style per-suite panels with one shared legend above. Label the geometric mean as a final group. Legend above the plot in one row. Avoid 3-D, dual axes, truncated bars.
- F3 verification cost: stacked horizontal or vertical bars per kernel, sorted by total, components = LLM generation, annotation repair, verifier (QCP+Coq) time; tokens as a second small panel (aligned x, same kernel order) rather than a second axis. Annotate totals above bars. Consider a median/total row. For a distribution view use a CDF (cf. arm-tv Figs 4-5). Full width, 2.0 in high; log scale only if range exceeds 20x and say so in the axis label.
- F4 outcome matrix: kernels (rows) by porting experiment (columns), cells with a symbol and a fill: proved equivalent (green `#009E73` + check), counterexample found (pink `#CC79A7` + cross), admitted/unproved (orange `#E69F00` + tilde or question mark), not applicable (white + dash). The symbol carries meaning, so grayscale and color blindness are covered. Use `imshow`/`pcolormesh` with thin white gridlines or a LaTeX table with `\cellcolor`. Add row/column totals. Inspired by LLM-Vectorizer Table 3 and LLMLift Table 1 counts.
- Tables (coverage, cost, source changes, counterexample classes): use `booktabs` (no vertical rules), `\small` or `\footnotesize`, right-align numbers with `siunitx`, a Total/Median row separated by `\midrule`, kernel names in `\texttt`. Counterexample classes: columns = class, definition, one-line example kernel, count (as LLMLift Figs 9-10 split rejections by reason). Do not use color to carry meaning in tables; bold the key cell instead (LIPIcs advice).
- Captions: one sentence stating the finding, then definitions. Say units, the baseline, number of runs, and the hardware.

## 4. Extra figures worth adopting

1. Ablation / scaling panel (Tenspiler Figs 12, 15): verification time vs kernel size or vector length with and without a key technique (e.g. our invariants strategy).
2. Counterexample gallery (LLMLift Figs 9-10, Alive2 bug writeups): a figure with a side-by-side diff of NEON vs RVV code at the divergent point, annotated with the failing input.
3. CDF of verifier time per kernel (arm-tv Figs 4-5), or an accuracy-by-suite table with one row per tool/configuration and "All" row (LLM-Vectorizer Table 3).

## 5. matplotlib quick rules

Use `plt.style.use("vekto-lipics.mplstyle")`. Full width `figsize=(5.5, h)`, half `(2.7, h)`. Save PDF (vector) plus PNG for review. Open the PDF in grayscale and with a deuteranopia simulator before submission. Do not put a SYNTHETIC label on real figures; `demo.py` uses one deliberately.
