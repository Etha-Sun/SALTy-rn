# 规则工具 v1.19：R52 已初始化 tuple 的常量分量投影（监督者 11-12）
你是规则工具 `tools/rvv_ptr_lower`（仓库路径 `/srv/home/yuechunsun/tools/lean/tools/rvv_ptr_lower/`，当前 v1.18.0）的维护者。工作目录是以前维护者 W05 的目录；先读工具 `README.zh-CN.md`、`../MSG-15.md`～`../MSG-17.md`（以前的规则需求格式与验收标准）和最近的 `rule_tests_v118.py`。
**不要直接改仓库里的工具。** 在 `work/rvv_ptr_lower-v119/` 里放完整的新版本（复制 v1.18 后修改），监督者复检后合入。

需求（c11 x32-transposec，详见 `/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c11-x32-transposec/work/REQUEST-TOOL.md`）：NEON 原版有 `const uint32x2x2_t v0_0 = vzip_u32(v1_0, v1_1);` 然后把 `v0_0.val[1]`、`v0_0.val[0]` 直接作为向量实参（vst1_u32）或用来初始化向量局部。R31 拒绝"向量实参不是普通变量"。现有 R44 只处理未初始化 tuple。
- **R52 改写：** 对由库中返回 tuple 的 intrinsic（如 vzip_u32）初始化的 tuple 局部，`.val[k]`（k 为整数常量）的读取机械地改成与统一库 v1.6 分量布局一致的形式。v1.6 中 `uint32x2x2_t` 的合同表示为 flat `unsigned int s[4]`，分量 0 占 0–1，分量 1 占 2–3（见 `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w31-intr-neon/work/REPORT-v16.md` 和 `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.6/neon/`）。具体做法由你设计（例如引入分量临时变量并用库里的 copy/提取合同；若库缺一个"取 tuple 分量"的 provider，写进 REPORT 由监督者交库维护者补，不要自己写合同）。
- 只接受：tuple 只被赋值一次、k 为常量、tuple 不被取地址或整体传递；其他情况拒绝。
- **语义依据**写进 README（ACLE tuple 类型的 val 数组语义）。
- **验收：** c11 的原版 A 经新工具 lowering 无拒绝，且 QEMU 差分（原版 vs lowering 输出）通过；夹具含正例和拒绝负例；变异测试能咬住；回归相对 v1.18（35 RVV + 40 NEON + 已有 E1 输入）只允许含此形态的文件变化，逐字节比较。
不要中途停下等我；长任务前台跑完再结束 turn。交付 `work/rvv_ptr_lower-v119/` 与 `work/REPORT-v119.md` 后停。
