# v1.7.4 接口说明

这是 v1.7.3 的只增式副本。旧 RVV、NEON 合同头的原有字节前缀、所有旧合同、旧 Coq 模型前缀保持不变；其他旧文件全部保持原 SHA256。

- 默认 `rvv/rvv_contracts_vlen{128,256,512}.h` 和 `neon/neon_contracts.h` 末尾追加新 provider。
- RVV 旧 `rvv_ops.json` 与 `gen_rvv.py` 保留原文。增量表是 `rvv_ops_v174.json`，发布生成器是 `gen_v174.py`（复用旧生成器函数，不运行它的旧 driver）。新库存清单为两个表的并集；重生成请运行 `gen_v174.py`，直接运行旧历史 driver 不会生成新增部分。门禁重新生成并逐字比较整份新头。
- NEON 新增由 `neon/gen_v174.py` 生成；新长度引理在 `NeonV174Facts.v`，RVV 的新定义与长度引理追加在 `RvvModel.v`。
- c33 的 AVL=0：在 base header 后 include `rvv_avl0_contracts_vlen<VLEN>.h`。kernel 规格提供全称 `vf` 和 `vsl0_ok(N,vf)`；调用 `__riscv_vsetvl_e8m2(avl) /*@ where(avl0) vf = vf */`。`vsl0_ok` 仅补 `vf 0=0`；`vsl0_positive` 可导出旧 `vsl_ok`。`vsl0_nonempty` 证明该条件非空。不改旧正 AVL 合同、不固定实现的中间 AVL 选择。
- `_mu` 入口覆盖请求中的 `maskedoff == source`，只持有一份只读资源，两个实参相等。mask=0 的 active lane 按原始位模式保持，包含 signaling NaN payload；mask=1 执行 canonical-NaN RVV 乘法。tail agnostic。
- `vwadd_wv_i16m4_tu` 覆盖 passthrough==wide source，尾部精确保留。输出指针与输入分离；规则工具的临时出参和随后的 copy 支持 C 源码的原地赋值。`vwaddu_wv` 和 widening reduction 同样支持 C 的 accumulator 赋值；不要求 C 左值与旧 accumulator 分离。
- 两个整数 sum reduction 在 `vl=0` 时保持输出 undef 资源，明确不承诺复制 seed。`vl>0` 时仅 lane0 为低32位 sum，其他 lane 是 agnostic tail。额外的真实指令边界测试使用 `_tu` C 入口给定已初始化目标并以运行时 vl=0 检查不写入，不能把这个 `_tu` passthrough 误当成 plain C 入口的已定义返回值。
- `vget` 按完整寄存器的低/高连续子组返回；reinterpret 保持整个 16-bit cell 列表，不只保持 active prefix。

环境前提：RVV 1.0，RV64，VLEN=128/256/512，little endian，vstart=0，frm=RNE；不观察 fflags。NEON 为 AArch64，FPCR=0（RN、FZ=0、DN=0、AH=0）；不观察 FPSR。差分编译 `-O2 -static -ffp-contract=off`，RVV 使用 Zig `-mcpu=baseline+v`。不会为排除 NaN 或整数回绕增加输入前提。

规范依据：RISC-V V 1.0 §6.3（AVL 与确定性）、§13.8（sqrt）、§14（整数 reduction / vl=0）、§3.4.3（mask/tail）；F 2.2 §NaN Generation（0x7fc00000）。
- https://docs.riscv.org/reference/isa/v20260120/unpriv/v-st-ext.html
- https://docs.riscv.org/reference/isa/v20260120/unpriv/f-st-ext.html
- Arm ACLE 的 `vpadalq_*`、`vmulq_*`、`vaddvq_*` 对应 S/UADALP、MUL、ADDV；这里保留低位回绕，不采用 C signed-overflow 的算术定义。

证据范围：本门禁为新合同的 QCP 前端/调用见证、Coq 定义及长度引理、真实 intrinsic 与模型逐比特差分和负对照；不是 kernel 整核等价性证明，也不是从 ISA 公理化模型导出的 intrinsic 可靠性定理。v1.7.3 各 ISA 旧运行记录保留历史来源，本门禁不把它们计作新验证。

可搬移性：新门禁仅从包内复制 source/合同/规则工具。copy helper 重生成使用运行目录内的最小配置，编译器及 include 路径从已钉住的外部工具链解析，不要求包的父目录是仓库，不读取 XNNPACK prelude。外部 QCP/Coq 和 ISA 工具链默认位置见 check.py；换安装位置可设置 VEKTO_QCP_HOME、VEKTO_ISA_TOOLS，二进制及配置哈希仍须匹配。

测试观察边界：普通 agnostic 输出仅保存 active prefix，不读取或保存 agnostic tail；TU 与整寄存器操作检查整个已定义结果。plain C intrinsic 在 vl=0 没有已定义、可观察的返回 lane，harness 对这类空前缀不求值；零 VL 的实际指令“不写目标”由带已初始化 passthrough 的边界探针单独检查。
