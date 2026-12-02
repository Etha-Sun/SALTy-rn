# 规则工具 v1.20：R53 整数实参的 floor（监督者 11-12）
你是规则工具 `tools/rvv_ptr_lower`（仓库路径 `/srv/home/yuechunsun/tools/lean/tools/rvv_ptr_lower/`，当前 v1.19.0）的维护者，工作目录是以前维护者 W05 的目录。先读工具 `README.zh-CN.md`、`../MSG-17.md` 和 `work/REPORT-v119.md`（上一版的格式与验收方式）。**不要直接改仓库里的工具**，在 `work/rvv_ptr_lower-v120/` 里放完整新版本，监督者复检后合入。
需求：QCP-019：QCP 对 double→int 转换生成类型错误的目标。c09/c10 的 XNNPACK 原版 NEON 有 `int num_batches = floor((rows + 251) / 252);`。详见 `/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c09-qs8-rdsum/work/pkg/proof/TOOL-BLOCKER.md`。
- **R53 改写：** 对调用 C 标准库 `floor` 的表达式 `floor(E)`，若 (1) 经 AST 确认被调函数是 `<math.h>` 的 `floor`（不是用户同名函数或宏），(2) E 的类型是整数类型，(3) 该调用的值立刻被（隐式或显式）转换为整数类型，则改写为 `qcp_floor_i64((long long)(E))`，外层转换保持不变。其他情况拒绝。
- provider `long long qcp_floor_i64(long long x)` 由统一库维护者同时在 common 中提供（合同：|x| ≤ 2^53−1，返回 x；宿主体 `(long long)floor((double)x)`）。你只负责改写和生成宿主声明/宏，不要自己写合同。
- **语义依据**写进 README：整数 E 转 double 在 |E| ≤ 2^53 时精确；floor 对整数值 double 返回自身；再转回整数得到 E。原程序在该范围外，若 double→int 越界属于 UB，范围前提由库合同的 Require 显式承担。
- **验收：** c09、c10 的原版 A 经新工具 lowering 无拒绝，且原版与输出的 QEMU 差分通过；夹具正负例（用户同名 floor、浮点实参、结果不转整数的情况都要拒绝）；变异测试能咬住；对 v1.19 的回归只有含此形态的文件变化，逐字节比较。
不要中途停下等我；交付 `work/rvv_ptr_lower-v120/` 与 `work/REPORT-v120.md` 后停。
