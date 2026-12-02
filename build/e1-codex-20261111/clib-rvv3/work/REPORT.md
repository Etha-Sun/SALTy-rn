# clib-rvv3：intrinsics v1.7.4 交付报告

本轮依据 2026-11-29 BRIEF 维护统一库。工作目录以外没有写入，没有修改 kernel、共享 v1.7.3 基线或 git 提交。

## 交付范围

`intrinsics-v1.7.4/` 完整复制 v1.7.3，再追加 31 个 RVV provider、8 个 NEON provider，另提供 VLEN128/256/512 的 AVL=0 命名合同。12 份请求全部有对应接口，没有因语义不确定跳过项。

旧头文件的原始字节前缀全部保留，35 个头里的 1,937 条旧合同逐条比较原文；旧 Coq 模型仅追加定义和引理，其他旧文件 SHA256 不变。旧合同空白变异负对照被拒绝。新表不允许覆盖旧 provider。

RVV 新增为：m2/m8 vv subtraction，m8 vv multiplication，m4 division，m8 sqrt，m8 signed compare / b4 mask，m8 mask-undisturbed scalar multiplication，s8/u8 m8 scalar clamp 和 signed store，signed widening TU accumulate，i32 m8→m4→m2→m1 extract，i32 m4/m2/m1 add 和 m1 move/sum/extract，unsigned widening add/sum/extract，signed16→f32 widening conversion，unsigned widening subtraction 和 u16→i16 whole-register reinterpret，以及两项 copy。NEON 新增四项 pairwise widening accumulate、两项 byte multiply 和两项 horizontal sum。逐条列表、用例数见 README-v174.md。

## 复用与新写部分

复用完整 v1.7.3 的 340 个 RVV provider、NEON 主库及其具名函数、数组资源引理和差分比较器；复用 gen_rvv.py 的类型与 map/store/vget/copy 模板。旧生成器和旧操作表原文保留，增量表是 rvv_ops_v174.json，发布生成器是 gen_v174.py。消费者审计库存须使用两张表的并集；普通默认合同头已经包含新增入口。

新写增量生成器、sqrt/masked-mul/widening/reduction 模型与长度引理、NEON 八项模型、QCP caller 见证、真实 intrinsic 数据驱动 harness 和门禁。规则工具整体 vendor 并钉住，copy 差分调用其真实生成体；重新生成出的 helper 头逐字节核对。已以禁用仓库自动发现的配置单独验证 helper 可重生成，不依赖包的目录深度或 XNNPACK prelude。

复用避免重写旧库及大部分新 LMUL 的算术语义；没有做有/无复用的对照，不能给出实测节省百分比。

## 语义边界与条件

- 固定 RVV VLEN128/256/512，RV64，little endian，vstart=0、frm=RNE；NEON AArch64，FPCR=0。不观察异常标志。编译前提 -O2 -static -ffp-contract=off 写入门禁命令。
- AVL=0 使用可选 avl0 header 和全称 vf / vsl0_ok；旧正 AVL 合同不改。新条件仅补 vf(0)=0，已证明与旧正 AVL 关系兼容且非空。
- `_mu` 支持请求中的 maskedoff 与源向量为同一只读对象，mask=0 保留精确位模式，mask=1 的 NaN 输出为 0x7fc00000。TU widening accumulate 的 tail 精确保留。C accumulator 赋值通过规则工具的临时出参与 copy 实现，不把 C 原地赋值误当成需要分离的两个输入资源。
- plain C sum reduction 的 vl=0 分支不承诺复制 seed，返回目标保持 undef 资源；另用已初始化 `_tu` 入口、运行时零 VL 检查真实 reduction 指令不写目标。
- 不增加无 NaN/有限数等输入条件，不改 A/Bopt，没有新公理或人工兼容改写。

## 证据范围

本交付为 intrinsic 合同库的模型、长度引理、QCP 前端/调用见证、真实指令逐比特差分及负对照。QCP 生成的 goal 文件编译，所有新增定义/引理通过 Print Assumptions 白名单检查。这不是 kernel 整核等价性证明，也没有宣称已从 ISA 形式模型推出每条合同的普遍可靠性。

v1.7.3 原运行记录保持历史来源；本门禁没有把旧日志视为新检查通过。每次差分均重新编译、运行两版 QEMU，Coq 现场计算模型比较；第二版和 all-ones 配置与第一版逐比特相同，因此共享同一份已验证输出数据。每项新 provider/VLEN 有逐位翻转负对照，AVL=0 另有 0→1 负对照。

## 开发重试记录

1. 原副本保留了只读权限；仅把自己 work 下的副本改为可写，基线未动。
2. 新 vsl0_bounds 证明补展开 vsl_app；zero fold 引理改为定义规约；NEON 长度引理复用已有 Zlength_correct / length_map / Zseq_length。没有改变模型定义来换通过。
3. Zig 开发编译先后遇到全局缓存只读、Zig cc 不接受 -march=rv64gcv、generic_rv64+v 缺基线 atomic features；按本机工具使用可写 run 缓存和 -mcpu=baseline+v。不是 intrinsic 差分失败。
4. copy 探针先后因对非局部向量左值赋值、向量值放在 scalar context 被规则工具拒绝；改为本任务实际使用的局部向量赋值探针，最终由原工具生成拷贝体，没有补工具规则。
5. 开发门禁 dev-gate-04 中 RVV 全部模型检查和 NEON 7/8 项通过，unsigned byte pairwise accumulate 不通过。原因是测试生成器在 8 位输入里放入 256/257，native C 截断但模型仍见原值。修复生成器、增加寄存器 cell 值域断言，定向重跑通过；合同/模型保持不变。最终重新运行全套。
6. 首次 --jobs 32 完整门禁 run-v174-final rc=0（138.65 秒）。可搬移检查随后明确解析外部工具路径，消除工具预配置对外层仓库位置的依赖；该检查逻辑变化后重新封装并完整验证。旧轮次保留，不替代最终身份。

## 需要监督者处理

审阅并发布本 work 下的 v1.7.4 副本，之后通知 12 个 kernel worker 更新 ledger 的库版本与 SHA256。c33 还需要采用可选 avl0 合同及 vf 前提；库没有替它修改 kernel 规格。旧 gen_rvv.py / rvv_ops.json 保留历史原文，审计新增条目应读取 rvv_ops_v174.json。

没有新的语义裁定或外部长命令阻塞。没有给其他 worker 发消息。公共库建设成本单独记账；本会话 token 和金额无法可靠读取，记为未知。

7. run-v174-accepted 的一次 QEMU7.2/VLEN512 进程返回 -11，完整门禁据此 rc=1；同一二进制与输入单独完整重跑 rc=0，输出与前一成功轮次逐字一致，异常根因尚未确定。审计同时发现 harness 不需要保存/读取 agnostic tail，已改为只保存可观察 active prefix；TU 和 whole-register 仍检查全寄存器，零 VL 由独立初始化目标探针覆盖。库合同/模型没有改动。最终对新的 harness 再完整复跑，不把单独重跑算作门禁通过。

8. 第一次搬移预检查因复制时忽略 __pycache__ 而缺少 v1.7.3 原有的历史 .pyc，被严格基线门禁拒绝。补回原字节文件，没有放宽基线检查；重新使用空目录复跑。

## 最终完整运行与搬移复跑

（以下在全部结束后填写，未完成轮次不算成功。）

最终包 MANIFEST-v174.json SHA256：`bc19c6e2ca4e7471e8f63ce0013be43acf2ba19765099da5bc8bdf73a90d0a18`。

- `run-v174-observable`：`complete=true`、`rc=0`、`--jobs 32`，147.42 秒；命令：`/usr/bin/python3 intrinsics-v1.7.4/check.py --jobs 32 --run-dir run-v174-observable`。
- `run-v174-relocated-final`：`complete=true`、`rc=0`、`--jobs 32`，141.18 秒；命令：`/usr/bin/python3 relocation/isolated/deeper/intrinsics-v1.7.4/check.py --jobs 32 --run-dir run-v174-relocated-final`。

两轮的 101 个 operation/VLEN 差分组清单完全一致：14,150 个输入用例、1,325,111 个可观察 lane，比特级 Coq 比较全通过。RVV 每组跑 3 个 QEMU 配置，NEON 每组跑 2 个；每组的逐位翻转负对照均拒绝。另有 AVL/zero-reduction 的 3 个 VLEN 边界组，714 个 AVL 输入在 3 个配置下通过，AVL=0→1 负对照均拒绝。

搬移复跑只复制库包，且显式设置 `RVV_PTR_LOWER_REPO=/nonexistent` 禁用外层仓库发现；仍从空 run-dir 完整通过。过程和摘要复制到包内 evidence/，这些历史摘要不参与后续门禁判定。

需要保留的限制：先前一次 QEMU7.2/VLEN512 异常退出的根因未确定；当时同 binary/输入的独立重跑成功。最终交付以修订 harness 的两个完整成功轮次为证据，不删除失败轮次，不设置忽略异常的自动重试。

## v1.7.5

依据 `MSG-LIB175.md` 与 c34 最新 `REQUEST-INTRINSIC.md`，完整复制监督者发布的 v1.7.4（MANIFEST SHA256 `bc19c6e2ca4e7471e8f63ce0013be43acf2ba19765099da5bc8bdf73a90d0a18`），交付目录 `intrinsics-v1.7.5/`。

仅新增 NEON `qcpo_vreinterpretq_u16_s16(uint16x8_t *qcp_r, const int16x8_t *a0)`。模型 `n_vreinterpretq_u16_s16 := map1 8 w16` 与既有反方向共享完全相同的位模型；输入/输出各 8 个 unsigned-short cell，保持输入，输出需独立 undef。新增长度引理与共享位模型引理，均无新公理。依据 Arm ACLE，该 intrinsic 为同一寄存器的 NOP 位视图，不做数值转换或 NaN quieting。没有修改 kernel、输入域或其他 intrinsic 合同。

全部 v1.7.4 旧头（包含历史快照）保留逐字节前缀，旧模型只追加新定义，其余旧文件原 SHA256 不变；原版 check.py 存入 baseline-v174/check.py。新门禁在 run 目录重建原 v1.7.4 快照并执行其原始门禁，现场复检三个 RVV VLEN、两版 QEMU、旧差分及负对照，然后检查 v1.7.5 新增部分。复用原门禁与模型，避免重写基线验证；未做成本对照，不估算虚假的节省比例。

新增入口另有三个集成 profile 的 QCP caller 与生成 goal 的 Coq 类型编译。NEON 本身固定 128 bit，不随 RVV VLEN 改变。差分输入包含所有 65,536 种 16-bit lane 位模式，以及轮换边界和随机向量：8,328 个向量用例、66,624 个 lane；QEMU AArch64 7.2/11.1.3 各跑一次，与具名 Coq 模型逐比特比较，另有逐位翻转负对照。reinterpret 没有算术 NaN 分支；全位模式覆盖也包含各类浮点特殊值所使用的原始位型。

开发重试：首次载入归档旧门禁时，其模块目录不含 v174/difftest.py，触发 ModuleNotFoundError。新入口显式把本包 v174/ 加入模块搜索路径；没有改动归档门禁或放宽检查。`--stage additive` 的正常部分运行固定 rc=3；单文件大数据开发检查被主动中断（rc=130，原 status 和中断说明保留），随后把同样的 8,328 个用例分成 33 个最多 256 行的数据块，配置 --jobs 32 编译，覆盖范围不变。部分运行不计作完整交付；旧轮次不覆盖、不作为本版的新证据。

新版本身份见 MANIFEST-v175.json / SHA256SUMS-v175。验证范围是 intrinsic 模型、长度/位视图引理、QCP 调用与真实 intrinsic 差分，不是 kernel 整核等价性证明。完成后停下，由监督者发布并通知 c34 钉住新库身份；不在其他 worker 目录写文件或发消息。

最终完整门禁与可搬移复检结果在完成后追加。

v1.7.5 最终 MANIFEST-v175.json SHA256：`b7bd75d36513ed792e023ff1dd39e20bf9d726785d41f856addc1230f1c73bea`。

- `run-v175-final`：complete=true，rc=0，jobs=32，237.60 秒；完整命令 `/usr/bin/python3 intrinsics-v1.7.5/check.py --jobs 32 --run-dir run-v175-final`。其内 v174-run/status.json 也为 complete=true、rc=0、jobs=32。
- `run-v175-relocated`：complete=true，rc=0，jobs=32，201.73 秒；完整命令 `/usr/bin/python3 relocation-v175/isolated/library/check.py --jobs 32 --run-dir run-v175-relocated`。其内 v174-run/status.json 也为 complete=true、rc=0、jobs=32。

两个路径的 coverage-v175.json 完全一致：8,328 个用例、66,624 个 lane、两版 QEMU bit-exact-pass、负对照拒绝；三个集成 profile 的 QCP caller/goal 编译通过。两轮均现场重跑 v1.7.4 的 14,150 个旧用例及负对照、三种 RVV VLEN 和 AVL/zero-reduction 边界；不使用历史运行结果代替。

搬移只复制库包，保留所有历史文件；显式设置 RVV_PTR_LOWER_REPO=/nonexistent，禁用外层仓库自动发现。交付摘要存入 evidence-v175/，门禁不信任或读取该目录。未修改 A/Bopt、未发布库、未向其他 worker 发消息；本轮到此停下，由监督者发布。

## v1.7.6

依据 2026-11-30 `MSG-LIB176.md` 与 c30 最新请求，完整复制监督者发布的 v1.7.5，产出 `intrinsics-v1.7.6/`。基线 MANIFEST-v175.json SHA256 为 `b7bd75d36513ed792e023ff1dd39e20bf9d726785d41f856addc1230f1c73bea`。

语义核查结论：无需弱化原 qcpo_vld1_u8 合同。新开函数名 `qcpo_vld1_u8_mixed`，原 full 合同与旧模型逐字节不动；输入需要完整8字节可读窗口的 UCharArray::mixed_full，输出8个byte，Some lane精确、None lane仅有0..255范围，输入资源按原有初始化状态归还。新合同采用既有 vld1q_f32/u32 mixed load 的 R47类外部intrinsic读入抽象；它不是从 undef_store_uchar 导出某个已初始化 store_uchar 的内存定理，也不宣称任意未初始化C读取均有定义。调用方不能观察/推断未知padding lane的具体值，且仍须证明完整窗口可读。

XNNPACK include/xnnpack.h 的额外分配与只读padding约定没有要求padding赋值；冻结A短尾部确实载入8字节后只存出r个有效byte。访问范围只做代码分析，没有保护页或故意触发异常实验，没有修改kernel或加“padding已初始化”的条件。

新增 `NeonMixedU8.v` 给出长度、合法byte范围、Some lane投影、已知前缀投影与不干扰、全初始化时与旧合同双向一致、任意具体完成值的关系、纯关系非空性等引理。新规则 `u8_mixed.strategies` 复用旧 UIntArray 模板特化为 UCharArray，实现 full/mixed、前缀full+undef/mixed的双向资源转换，保持None。四项可靠性证明经StrategyCheck生成目标并编译；所有新增定义、引理和策略证明通过Print Assumptions白名单，禁止项检查通过，没有新公理。

调用方可直接用新名；或在QCP单元中 include vld1_u8_mixed_alias.h，把原名映射到新名，不改冻结C/native。需要显式 `include strategies "u8_mixed.strategies"`，`-slp` 仅映射策略目录，且先用cpp展开别名。单态u8_some_all/u8_some_pre与旧some_all/some_pre定义相同，供where子句使用。caller模板验证原full API、新mixed API、完整full资源转换、有效前缀full+padding undef以及资源归还；三个集成profile全部解析并编译生成goal。NEON本身固定8字节，不依赖RVV VLEN。

新增差分使用7,600个实际完全初始化的24字节缓冲区：17个合法偏移、r=0..8、四种padding值、边界/随机内容及每个lane的全部256种byte模式；QEMU AArch64 7.2和11.1.3各运行一次。每个输出的全部8个byte均与具体内存full模型逐比特一致，同时检查相应mixed关系；1,836个padding变体分组的有效前缀一致。逻辑None状态仅由ghost模型描述，运行时不制造未初始化数据。负对照包括完整结果位翻转、仅mixed关系中的已知byte位翻转、None输出值256，均需因Coq比较不成立而拒绝，不能把解析错误/超时算作负对照成功。

复用 v1.7.5 原门禁（其中再现场重跑v1.7.4三个RVV VLEN及两版QEMU）。本版只增新关系、引理、策略、caller和差分；没有重写旧库算术。未做有/无复用对照，不给出虚构的成本节省比例。

开发重试：一个纯引理中把boolean比较当作等式重写失败，改为显式证明比较结果=true后重写，未改模型；where子句不接受some_pre{Z}的显式类型语法，改用同定义单态ghost helper；两次prefix Require检查在未加载策略时失败，确认-slp只做路径映射，补显式include后原预条件成功。四项策略可靠性证明没有删除约束或新增公理。开发检查dev-v176-additive为部分运行，rc=3，不算完整交付。

新版本身份为MANIFEST-v176.json / SHA256SUMS-v176。此交付是带既有R47建模边界的intrinsic合同、资源策略与差分证据，不是整核C/ISA等价性定理。完成后停下，由监督者审阅发布并指导c30使用新名与mixed前提；没有向其他worker发消息或写其目录。

最终完整门禁、搬移复检结果在完成后追加。

v1.7.6 最终 MANIFEST-v176.json SHA256：`c3541afbe423865a4f3ea65679964d88a4396c8f29145d856695dae16b8cf3d2`。

- `run-v176-final`：complete=true，rc=0，jobs=32，358.97 秒；完整命令 `/usr/bin/python3 intrinsics-v1.7.6/check.py --jobs 32 --run-dir run-v176-final`。其内 v175-run/status.json 与 v175-run/v174-run/status.json 均为 complete=true、rc=0、jobs=32。
- `run-v176-relocated`：complete=true，rc=0，jobs=32，282.77 秒；完整命令 `/usr/bin/python3 relocation-v176/isolated/library/check.py --jobs 32 --run-dir run-v176-relocated`。其内 v175-run/status.json 与 v175-run/v174-run/status.json 均为 complete=true、rc=0、jobs=32。

两轮 coverage-v176.json 完全一致：7,600 个用例、60,800 个 byte lane；QEMU 7.2/11.1.3 逐比特一致且通过 full 模型和 mixed 关系检查；1,836 个 padding 变体分组有效前缀一致；三个负对照均因 Coq 模型比较不成立而拒绝。VLEN128/256/512 三个集成 profile 的 caller/goal 编译通过。每轮都现场重跑 v1.7.5 的 8,328 个用例及 v1.7.4 的 14,150 个旧用例、相应负对照和三个 RVV VLEN，并非引用历史成功记录。

搬移只复制库包到 relocation-v176/isolated/library；运行前显式设置 RVV_PTR_LOWER_REPO=/nonexistent，禁用外层仓库自动发现。finish_v176.py 核验两轮完整状态、源文件清单与 coverage 相等，并重新核验监督者发布的 v1.7.5 全部文件哈希未变。交付摘要存入包内 evidence-v176/，门禁不读取该目录；工作目录 completion-v176.json 汇总最终身份与结果。

需要监督者处理：审阅上述 R47 类外部读入建模边界，发布 v1.7.6 后指导 c30 选择新名和 mixed 前提；该边界没有被包装成整核或任意 C 未初始化读取的证明。无需弱化旧合同，没有新增公理、修改 A/Bopt、发布共享库或向其他 worker 发消息。所有本轮检查已结束，无后台任务；按消息要求到此停下。
