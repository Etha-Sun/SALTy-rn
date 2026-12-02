# 已核查的应用域与观察

已形成 `pkg/spec.c`。三种 VLEN 的规格组合/比较函数共 42 个义务已分别检查；内核整合与完整重放仍在进行，尚不声称完整门禁通过。

固定 XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`：

- [VEKTO-C-候选] `src/tensor.c:50–79,318–344`：qint8 零点∈[-128,127]，scale 有限、正规、正。
- [VEKTO-C-候选] `src/microparams-init.c:674–704`：pm∈[1,32768]，nm∈[-32767,32768]且非0；不能排除32768。init 将输入/输出零点直接复制到 kernel 参数。
- `src/operators/unary-elementwise-nc.c:128–131,266–277` 选择 qint8 lrelu config 并调用真实 init；`src/configs/unary-elementwise-config.c:2732–2735` 的 AArch64 分支使用 scalar-params init。
- `src/operators/unary-elementwise-nc.c:372–397,439–456` 接受非空 batch/channels 和 stride≥channels，连续域的调度大小为 batch_size×channels 字节。`src/operator-run.c:1357–1366` 执行实际 ukernel 回调。batch=channels=stride=1 满足这些检查，反例可达。
- 配置调度选择的是 XNNPACK NEON u32，E1 的 A 是 SALTy 的 u8 提取函数；调用链提供参数/调度条件依据，本轮没有动态执行完整 operator，也没有把 u32 冒充本轮运行的 A。
- [VEKTO-C-018] 输入与输出分离，非原地。A 尾部读取8字节；测试输入800个已初始化字节、最大 n=769。最终合同应要求足够可读 padding，输出只需 n 字节。访存范围只做代码分析。

观察为输出字节精确相等，不使用容差。测试执行原 init 整个翻译单元和原 scalar kernel 函数体；没有手填倍率或模型 init。输入/参数保存和输出范围之后的内容保持均纳入测试。

旧包的全 int32 参数域仍单独保留：原 A 的 INT32_MIN 取负没有 C 定义；Bopt 原版没有该取负表达式。真实 init 域排除 INT32_MIN 有上述代码依据，但不能据此声称已经修复或证明旧包的全域目标。

补充的类型事实没有收窄实际输入：`sizeof(int8_t)==1`、模 1 为零是类型恒等式；`qlr_byte_list(A)` 已由 `CharArray.full` 推出（`MemoryFacts.char_full_range`）。正地址和可读范围要求蕴含 `batch<=2^64-8`，显式同值上界用于 QCP 算术。输入前置拥有 n+7 字节，输出观察只包含 n 字节。

`Witness.v` 是纯域与数值输出的 Coq 见证，取本轮实际 init 的 case 0：n=1，输入首字节 1，零点 0，PM=32768、NM=16384，修复版和 NEON 输出 127。完整原生重放以不同的已初始化输入、输出及参数对象展现实际 C 调用的空间可满足性；这不新增关于 QCP 抽象地址参数的公理。
