# c34 qu8-f32-vcvt 执行计划

2026-11-29。已完整读取 BRIEF、E1-COMMON（含追加章节）、E1-BATCH-NSV，并以新服务器补充为准。当前分支 `vekto`；仓库有大量其他任务的改动，仅写本 work 目录，不提交 git。

## 对象与差异

- A：冻结的 `impl/qu8-f32-vcvt.A-neon.c`，来源 be16280c7。每次读 8 个 uint8，16 位宽加实现减零点，signed16 扩展到 signed32，再转 float 并乘 scale。尾部仍读 8 字节，按 4/2/1 元素写出。
- Bopt：冻结的 `impl/qu8-f32-vcvt.Bopt-rvv.c`，来源 80feb4564。先将 int32 零点转成 uint8；e8m2→e16m4→e32m8，每轮处理两个 VLMAX 块并交错算术，尾部 strip-mining。三个 VLEN 的 VLMAX 分别为 32/64/128。
- 两侧均保留原样。输入输出分离使用 C-018；A 尾部可读范围只作代码分析，合同需提供 n+7 字节的充分范围；不做触发内存异常的实验。

## 语义风险与候选反例

- 当 zero_point 超出 uint8 范围时，B 的参数截断与 A 的 signed16 wrap 可能不同。例如 zp=256、input[0]=0、scale=1，静态计算 A=-256、B=0；尚未在 C/QEMU 复现，不能作为实测结论。先查 XNNPACK init/调用链，确认 C-007 的具体依据再采用；BRIEF 所述 vegeta C-007 通过仅作历史提示。
- A 对 INT32_MIN 取负有有符号溢出风险，旧包修改过 A；不得直接继承该修复。本轮优先核实真实调用零点范围，禁止未经批准修改 A。
- int16→binary32 在此范围内精确；scale 引起的 NaN/Inf/零结果需明确输出关系。按已定政策处理 NaN 差异，不复制旧包未经审查的观察放宽。
- n、指针运算范围、参数与缓冲区分离，以及舍入模式 RNE 应在合同和 ledger 明示。

## 复用清单

1. 统一 intrinsic 库只用 `build/e2e3-workers-20261106/intrinsics-v1.7.3`。清单及三个 RVV 合同头的 SHA256 已记入 `intrinsic-audit.json`，不可在包内补 intrinsic 合同。
2. 旧 qu8-f32-vcvt 包：已读 README 和复用图对应条目；优先评估 `spec.c`、`proof/coq/{Model,UnsignedModel,RvvModel,ProgramModel,ProgramFacts,UnsignedProgramFacts}.v`。只取规格设计和数学引理；旧 shim、已修改 A、旧 B0、历史 .vo/status 不作为当前证明。
3. W16 `w16-e3-qs8f32cvt/work/pkg-v3/proof/check.py`：复用门禁结构（源码身份、lowering、目标重生、Coq DAG、假设、witness、difftest、call closure），但其 NEON u32 对 AVX2 的证明不能直接算作本题 NEON u8 对 RVV 证明。其旧内存预算、工具绝对路径查找等按本批要求替换。
4. E1 c16-qs8-vcvt 包作为 RVV/NEON 结构参考，c14-f32-vrndne 作为可搬移门禁参考。工具整体 vendor 到 pkg/tools-vendor，钉哈希，不依赖活跃仓库工具。

## 已确认阻塞

VLEN 128/256/512 三份合同头都缺：

- `qcp_p_vwsubu_vx_u16m4`
- `qcp_p_vreinterpret_v_u16m4_i16m4`
- `qcp_p_vfwcvt_f_x_v_f32m8`

其余五项 RVV intrinsic 已覆盖。精确名字映射、调用行和文件哈希见 `intrinsic-audit.json`，申请见 `REQUEST-INTRINSIC.md`。按 E1-BATCH-NSV 第 3.4 节，库缺 intrinsic 是本轮明确停止条件；不是等待计划批准，也不是因工作量停止。

## 补库后的执行顺序与估计

1. 校验新库清单及完整调用覆盖；冻结源身份，追踪 XNNPACK 的 uint8 零点来源。
2. 原版 A/Bopt 用 zig 交叉编译，在 QEMU 上跑 VLEN 128/256/512 的差分，覆盖零点/输入边界、批长 1..尾部及双 VLMAX 周边。记录命令、工具哈希、编译前提及原版反例（若有）。
3. 工具生成 lowering；按共同数学逐元素模型证明 NEON 主循环和 4/2/1 尾部，以及 RVV 双块和一般 vsetvl 尾循环。不能固定 vf=min 来替代全称 vsetvl 参数。
4. 组装 pkg 门禁，含合同逐字比较与变异检查、difftest 重跑、call closure、witness、策略可靠性和假设白名单；Python 记录资源，不依赖 /usr/bin/time。开发 jobs=8，最终 jobs=32；QCP≤64 GiB、coqc≤32 GiB，均外层有限 timeout，无 Coq 战术 timeout。
5. 从空 run 目录跑完整门禁，再复制 pkg 到另一位置完整复跑；部分运行不得 rc=0。预计单次超过两小时则交监督者运行。

补库后估计 1–2 个工作日，取决于库新增转换引理与双块循环义务；此估计未经实测，不据此停止。复用预计省去重复建立宽加/符号解释/精确转换数学模型的数小时，尚无受控成本比较，不能报告实测节省比例。

## 2026-11-29 v1.7.4 恢复更新（覆盖此前阻塞状态）

按 MSG-LIB174 改用 v1.7.4，并在 pkg/ledger.json 钉 MANIFEST-v174.json / SHA256SUMS-v174。旧三项 RVV 缺项已解决。工具整体 vendor、两侧 lowering 已完成；三 VLEN 原版差分和 RVV lowering 差分已完成，结果见 REPORT。C-007 已从条件登记表确认并补记当前 XNNPACK 的真实检查依据。新的完整调用审计发现 NEON qcpo_vreinterpretq_u16_s16 缺失，已更新 REQUEST-INTRINSIC；按 MSG-LIB174 停止条件等待统一库补齐。旧 v1.7.3 审计/申请保留为历史，不能代表当前库状态。

## 2026-11-30 v1.7.5 恢复

已完整读取 MSG-c34-RESUME 和共同要求。v1.7.5 补齐 NEON reinterpret，生成后全部 intrinsic/copy 入口已覆盖；已验证库 manifest 全部源哈希并在 ledger 钉 MANIFEST-v175.json。上轮两份缺项申请作为历史保留，本轮不再据此停止。

c33 新鲜完成的 qs8-f32-vcvt 包可复用浮点观察、内存/列表引理、策略和逐义务证明门禁。当前明确采用与旧 qu8 包一致的数值相等或双方 NaN 观察，scale 任意 binary32；不是位等价，也不需要通过有限 scale 或 C-017b 缩域。无符号转换数学模型与本题独立双 VLMAX 主循环重新证明。QEMU 7.2 配置保留；若出现监督者所述空 stderr 的偶发 -11，保留日志并在新目录重跑。
