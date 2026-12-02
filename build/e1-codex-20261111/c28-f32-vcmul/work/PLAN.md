# c28 f32-vcmul 执行计划

日期：2026-11-29。按 BRIEF、E1-COMMON 全文及 E1-BATCH-NSV 执行；批次补充优先。分支为 `vekto`，已有大量其他工作，不改动。仅写本 work，不提交 git，不使用 subagent。

## 差异与可能反例

A 是固定四 lane NEON，尾部读四 lane、按 2/1 lane 存储。输入为 planar `[real[n] | imag[n]]`，batch=4*n，输入末尾需要三个 float 的可读 padding（仅代码分析，不做内存边界实验）。Bopt 为 e32m2 软件流水，预载下一块，随后存当前块，末尾排空。当前块起点是 i-vl；i 是已加载元素总数，循环末尾更新 vl 与 i，因此变长最后一块并不直接构成错位。

两侧逐 lane 实部都是 `(ar*br)-(ai*bi)`，虚部都是 `(ar*bi)+(ai*br)`。必须固定 RNE、gradual underflow、`-ffp-contract=off`、`-fno-fast-math`；不能默认为 FMA。先用真实原版/QEMU 比较 VLEN128/256/512，重点覆盖 n=1..4、容量边界、不同最后 vl、有限取消、subnormal、Inf、NaN。NaN 若有差异按 C-017/C-017b 登记，不修复代码。有限数运算顺序差异保留不等价。

使用 C-018 输入输出分离，不增无依据输入条件，不改原版。

## 复用清单

- 统一库 `build/e2e3-workers-20261106/intrinsics-v1.7.3/`：NEON 合同、Coq 模型及数组策略；RVV 通用数组模型与三种 VLEN 合同；钉 MANIFEST-v173.json、SHA256SUMS 与实际依赖文件。
- 旧 `verified/f32-vcmul`：spec.c 的 planar/padding 形状、ComplexModel.v 和数学引理，可复用数学描述；旧合同、旧 B0 证明和历史成功记录不继承。
- c14 pkg：原函数体交叉编译/QEMU、命令与 status 记录结构、逐项合同/变异门禁框架。旧绝对路径和旧库版本必须替换。
- c02：原版反例优先、浮点顺序不修的处理方式。
- 当前 `tools/rvv_ptr_lower/` 必须整体 vendor 后钉哈希，只从包内调用；不手工 lowering。

## 库覆盖检查

已逐项检查 Bopt 六种 intrinsic 对三份 VLEN 合同的精确名字：五种已有，`__riscv_vfsub_vv_f32m2` 对应的 `qcp_p_vfsub_vv_f32m2` 三份均缺。库里只有 m4 的 vv subtraction 和 m2 的 vf subtraction，不能互换或在本包补定义。NEON 所需 vmlaq/vmlsq、load/store/getters 已有。

## 执行与成本估计

1. 本计划写完继续第二阶段 a，保留真实原函数体的有限差分证据；不依赖缺失合同。
2. 输出 REQUEST-INTRINSIC.md，请监督者统一补齐 m2 vv subtraction；不绕开库缺项，不启动依赖缺项的 QCP 证明。
3. 补库后再 vendor 工具、组装完整可搬移 pkg、重建 A 和软件流水 Bopt 的 VC，编译数学桥接与策略、逐条 Print Assumptions 白名单检查。
4. 开发 --jobs 8，最终空目录门禁 --jobs 32，QCP 64 GiB/coqc 32 GiB/有限外层 timeout；status 用 Python resource，无 /usr/bin/time 依赖；复制 pkg 后再完整复跑。

预估差分和覆盖审计几十分钟；补库后完整 C/Coq 桥接与流水不变量需数小时，不能以工作量为由停止。任何单次预计超过两小时命令交监督者。复用可省去数学模型与 runner 设计，粗估准备工作节省约一半，非实测。token usage 无可靠接口时记未知。

## 2026-11-29 恢复更新

MSG-LIB174 已解除 m2 vv subtraction 的库阻塞，现改用 v1.7.4（MANIFEST-v174.json、SHA256SUMS-v174 已进入初步 ledger）。MSG-RESUME-NSV 已完整读取；继续直到既定交付或明确停止条件，不因旧额度口径停止。当前详细进度见 REPORT.md；不重做已通过的原版分析和前端，先处理余下 VC，然后仅做完整门禁及搬移复跑。

## 完成

2026-11-30 UTC：v1.7.4交付版空目录完整门禁和只复制pkg后的异路径完整复跑均已通过，配置均为 --jobs 32。原版NaN位差异保留，C-017b/C-018及公开契约下的三种固定VLEN部分正确性等价验证完成。见 REPORT.md、VERIFICATION-SUMMARY.json。
