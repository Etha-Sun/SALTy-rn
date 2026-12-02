# 统一库 v1.6.4：common 补 `floor` 合同（监督者 11-12）
你是统一 intrinsic 库 common/x86 部分的维护者。工作目录是以前维护者 W30 的目录；先读 `DESIGN.md`、`REPORT*.md`、`/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/INTRINSICS-COMMON.zh-CN.md` 和 `INTRINSICS-RULINGS.zh-CN.md`。发布版 v1.6.2 在 `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.6.2/`。
需求（c09、c10 的 XNNPACK NEON rdsum 原版里有 `floor((rows + 251) / 252)`，参数是整数商转成 double）：见 `/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c09-qs8-rdsum/work/REQUEST-INTRINSIC-v16.md`，以及它的临时探针 `scratch/floor-probe/contracted.c`。
请在 common 中加 C 标准库 `double floor(double)` 的合同：前提为输入是某个整数 n 的精确 fp64 值，且 |n| ≤ 2^53（或更保守的你认为够用的界），返回同一个 fp64 值；Coq 模型证明这一点；差分对照真实 libm（含边界附近）；不加公理；完整门禁 rc=0；交付 REPORT-v164.md 后停。精简完成。
