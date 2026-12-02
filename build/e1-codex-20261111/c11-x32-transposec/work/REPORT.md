# 2026-11-13 交付：完整本地与 pkg-only 异地门禁均 rc=0

结论：在既定调用前提、QCP/C 内存模型和发布 intrinsic 合同下，冻结 NEON A 与 RVV Bopt（VLEN 128/256/512）的完整 VC、公共 caller 和共同最终观察均已闭合。本地与仅复制 `pkg/` 的异地完整门禁实际退出码均为 **0**，`partial=false`、`proof_complete=true`。没有修改冻结内核算法，没有新增输入域条件、intrinsic 合同或公理。

| 完整运行 | 根结果 | 联合递归 coqchk | 阶段墙钟合计 |
|---|---|---|---|
| [本地](runs/complete-v166-final-r1/status.json) | rc=0 | rc=0，994.548 秒 | 2908.155 秒 |
| [pkg-only 异地归档](runs/relocated-complete-v166-final-r1/status.json) | rc=0 | rc=0，999.899 秒 | 2913.368 秒 |

每次完整运行都重新执行：发布库/工具/676 项文件 pins 与合同变异拒绝、规则 lowering、策略可靠性、8 个原版/lowering O0/O2 差分配置（各 4388 用例）、NEON 374 个内核字段加 13 helper 字段、各 RVV 441 个字段及 4 个继承策略字段、各 caller 7 个字段、联合证书编译和递归 coqchk。所有阶段成功后再次确认包文件未变；部分阶段单独成功仍返回 3。

精确执行命令（两个 run 目录执行前为空）：

```sh
cd /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c11-x32-transposec/work/pkg
python3 proof/check.py --jobs 32 --run-dir ../runs/complete-v166-final-r1

cd /tmp/c11-pkg-only-v166-final-r1/pkg
python3 proof/check.py --jobs 32 --run-dir /tmp/c11-pkg-only-v166-final-r1/replay
```

异地启动前仅复制 pkg，没有复制 work/impl、work/runs 或旧证明对象。归档是结果的选择性副本，原执行路径、选择范围和校验值见 [archive.json](runs/relocated-complete-v166-final-r1/archive.json)。两个门禁终止后仅更新 ledger 的结果元数据；实际受检 ledger、最终 ledger 哈希及未变的 676 项源码 pins 见 [final-gate-results.json](audit/restart-v166/final-gate-results.json)。该更新没有改变合同、证明、源码或工具。

统一库为 **v1.6.6**，发布 manifest SHA256 `27623ca91efdc62e9db33c2dad5bed71fd4fceab478b3bcbd881ed66da60dc09`；规则工具为 **rvv_ptr_lower 1.21.0**，SHA256 `431eba80b86ab16821d5ba05bcbd7babbae20226ba84a02fbeccb8677292c37c`。发布合同和模型逐字校验；仅沿用已声明的未使用历史 inventory 元数据省略。

条件继续采用 C-018、C-022/XNN32 既定正宽高调用域、既定对齐和可读/初始化窗口、C-031/C-024 单对象及可表示跨度/尾后地址，无地址回绕。H=1 时仍允许满足既定对齐的任意 UInt64 input_stride，没有添加全局 signed-stride 限制。详见 pkg/spec/DOMAIN.zh-CN.md 和 ledger。结果限定所列 LP64、little-endian、uint32 及 QCP/发布模型；未另行声明 ISA 证明或 C 总终止定理。

冻结 A/Bopt 不变；唯一人工兼容改写仍为用户已签字的 `bh = bh;`，补丁 SHA256 `db032f9ae52b258955176025be7f062c31f2472ef6b094b746482ff790c5eca2`。没有 A_fixed/Bopt_fixed。C/头文件/补丁只含英文。联合证书的 12 项环境假设全部属于标准白名单，没有 `addr_of_arrow_field_inv`。jobs=32；内核 coqc 外层 600 秒/16 GiB，联合递归检查外层 3600 秒/32 GiB；证明脚本没有战术级 timeout。

复用：全部既有 NEON 字段证明源码重新编译；RVV 334/441（约 76%）安全/调用字段使用既有通用战术，72 个 store 字段复用 option-memory 拆分/合并引理。新工作为精简并汇合循环注解、阶段更新、发布 strided-load 模型的字节/word 桥接、范围算术、完整证书与公共 caller。该比例按义务计数，不是工时估计。

重试：旧 RVV 生成各 14400 秒无目标，现通过完整循环断言与切点、域/指针关系封装降至每配置约 32 秒；内核 C token 不变。修正证明注解语法、字节地址切点、截断除法归一化、frame 提取/合并、Coq 模块映射和同轮模型依赖共享；所有内核字段由源码重新编译。失败/部分运行及历史报告保留，不改写成成功记录。

需要监督者处理的事项：**无**。旧超过两小时的 RVV 命令已废止，无需代跑。

---

以下为完成前记录，所有“当前/待完成”措辞仅表示当时状态：

# 2026-11-13 重启：全部内核与 caller 已闭合，完整门禁正在复验

当前不能将正在运行的门禁记为成功。冻结源码、模型与证明已完成，正在本地及仅复制 pkg 的异地目录从空目录完整重放。

- 已完整读取 MSG-20、E1-COMMON 全文、BRIEF、所有历史 REPORT、MSG-11a 与 MSG-15a。采用 v1.6.6 / rvv_ptr_lower 1.21.0。
- 冻结 A/Bopt、已签字 `bh = bh;` 补丁均未变化；无 A_fixed/Bopt_fixed，无新输入域条件，无新 intrinsic 合同或公理。C/头文件/补丁没有中文。
- 保持 C-018、既定正宽高调用域、C-031/C-024；H=1 时没有添加全局 signed-stride 上界。provenance 仍为明确的调用前提，不以数值不等式冒充完整 C 对象模型。
- `runs/rvv-optimized-v166-r2`：三种 VLEN 实际生成及 B1 全过；每种 441 个原始字段（另有辅助目标），生成约几十秒。旧版每种 14400 秒超时命令已经废止，不再需要监督者代跑。
- `runs/gate-v166-v121-r1`：新库上 NEON 374/374 内核字段与 13 helper 字段完整组装，387 字段证书 coqc 通过，递归 coqchk rc=0（约 853 秒）；该根仍诚实返回 partial rc=3。
- `runs/rvv-full-v166-r1/{128,256,512}`：各自从证明源码重放 441/441 字段全过。模型对象从本轮 NEON 阶段开始共享，避免 Coq 重编译依赖版本冲突；不复用旧内核证明二进制。
- `runs/rvv-certificate-v166-r2/{128,256,512}`：各自完整原始 VC_Correct（441 字段及 4 策略字段）组装 coqc 通过，全部假设属于标准白名单。
- `runs/caller-v166-r4`：三种公共 caller 各 7 字段全过；声明完整复制实际内核单元合同，postcondition 逐字一致；结果长度、幂等性与非空域见证引理已证明。
- `runs/joint-v166-r1`：联合证书 coqc rc=0、标准假设检查通过，递归 coqchk rc=0（1040.558 秒）。该独立阶段仍为 partial rc=3，不能替代完整根门禁。
- `runs/complete-v166-final-r1` 与 `/tmp/c11-pkg-only-v166-final-r1/replay`：完整门禁正在运行；异地仅复制 pkg，没有复制 work/impl、work/runs 或旧证明对象。两边目前原函数体差分、lowering、策略与 pins 已通过。

复用：NEON 的 374 个内核字段全部复用既有证明源码并重新编译；RVV 的 334/441（约 76%）安全/调用字段由既有通用战术闭合。72 个 store 义务复用已有 option-memory 拆分/合并引理；新补列阶段更新、发布 strided-load 模型的字节/word 桥接、调用范围算术和公共 caller。按义务数量衡量节省大量重复劳动，不把该比例冒充开发时间比例。

重试记录：保留全部失败/部分运行。修正了旧生成器的多存在变量语法、注解中的字节地址/指针算术区别、C 截断除法的证明归一化、Coq 模块映射、frame 提取脚本以及依赖共享。所有改动均为证明/注解/门禁工作，内核 C token 校验不变；没有为了证明修改内核算法或削弱后置条件。

范围：这是所列 QCP/C 模型、发布 intrinsic 合同和调用前提下的完整 VC 与调用闭合/共同观察证明；不是 ISA 证明，也未另建 C 总终止定理。当前仍需等两次完整门禁实际 rc=0 后才能完成交付。

---

# c11 新线程接续：版本升级与 NEON 重放完成；E1 主目标仍未完成

已完整读取 HANDOFF-c11.md、E1-COMMON.zh-CN.md 全文、BRIEF.md、原 REPORT.md、MSG-11a-c11.md 与 MSG-15a-r53.md，并按其中约束执行。原报告完整保留在下方及 audit/handoff-v121/REPORT-before-upgrade.md；下方 v1.6.2/v1.19 与旧运行结论均为历史记录。

## 本轮结果（2026-11-12）

- pkg 已钉定规则工具 **v1.21.0**（sha256 431eba80b86ab16821d5ba05bcbd7babbae20226ba84a02fbeccb8677292c37c）和统一库 **v1.6.5**（SHA256SUMS sha256 9d9039c51f3ea83aa56551667deec80f538182e137c2a58e3f25235a48bedf18）。发布 manifest 中的实际文件逐一校验并复制；保留既有未用 inventory 元数据省略声明，未改写任何 intrinsic 合同。
- 用新工具重新生成 A/Bopt lowering。NEON C/头文件及 RVV C 均与旧版逐字相同；RVV provider/prototype 仅生成版本注释改变。变更清单和旧输出在 audit/handoff-v121/。冻结 A/Bopt 不变，无语义修复。已签字 bh = bh; 补丁 sha256 db032f9a…及前后 C 哈希不变。
- **runs/neon-generation-v165-v121-r1**：真实 QCP 生成 387 项，B1 通过；新 goal 与 runs/neon-c031-r1/qcp/neon_goal.v **逐字相同**。
- **runs/neon-proofs-v165-v121-r1**：新版 goal 上 374/374 内核字段 coqc 通过，jobs=32，每进程 16 GiB、外层 600 秒。
- **runs/neon-certificate-v165-v121-r1**：13 项 helper 与 374 项内核字段组装 387 项原始 VC_Correct，coqc rc=0，12 项环境假设均在标准白名单，无新公理。此阶段按约定返回 partial rc=3。**本轮未重跑递归 coqchk**，不能把历史 coqchk 记为本轮新检查。
- **runs/preflight-v165-v121-r2**：本地前置门禁全部检查通过，native 差分 rc=0；根 rc=3、partial=true。8 个 O0/O2 原版/lowering 构建配置执行 4388 用例；RVV 分别覆盖 VLEN128/256/512。有限测试不等同于证明。
- **runs/relocated-preflight-v165-v121-r1**：只复制 pkg 到 /tmp/c11-relocated-v165-v121-r1/pkg 后，异地前置门禁同样全部通过，native 差分 rc=0，根 partial rc=3。归档保留命令/状态/输出；archive.json 标明这是前置门禁，**不是要求中的完整异地 rc=0 门禁**。结果落账后包与该快照只差 ledger.json 元数据，比较见 audit/handoff-v121/relocation-snapshot-diff.json。
- 当前包 548 项文件 pins 校验通过；版本/冻结源哈希与时间见 audit/handoff-v121/version-audit.json。未使用战术级 timeout。各运行命令、耗时和外层资源限制在 run/status.json；本接口未提供可靠 token usage，记为未知，不记零。

## 条件与复用

继续采用监督者批准的 C-031/C-024：整个输入窗口处于一个 C 对象且不发生地址回绕；保持 C-018 和既有调用域，H=1 时不添加全局 IS<2^63 限制。没有新条件、新公理、工具/库缺项或待批准 C 修改。

本轮直接复用全部既有 374 项内核字段证明、helper 组合器及门禁结构，没有新写数学证明。新版实际 goal 逐字相同，复用的是可重新编译的证明源码，未把旧二进制当作新结果。

## 需要监督者：超过两小时的 RVV 生成

未找到成功的 C-031 RVV 长运行状态；旧监督者日志只有错误 cwd。新版三个 VLEN 的短时入口检查见 runs/rvv-smoke-v165-v121-r1：生成/预处理均 rc=0，QCP 按刻意设置的 1 秒外层限时返回 124，**不是实际 goal 完成或证明失败结论**。

依 HANDOFF-c11.md 的“若 RVV 生成需要超过两小时，写精确命令并停止”及 E1-COMMON 的长任务规则，本轮停在监督者长运行交接点。请执行：

```sh
cd /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c11-x32-transposec/work/pkg
python3 proof/run_rvv.py --jobs 32 --qcp-timeout 14400 --run-dir /tmp/c11-rvv-c031-v165-v121-long-r1
```

每个 QCP 32 GiB、最长 14400 秒，三个 VLEN 配置 jobs=32 共享池。成功生成也仅 rc=3；随后仍需三个实际 RVV VC_Correct/调用闭合、共同最终观察组合、新版递归检查，以及本地完整门禁 rc=0 和只复制 pkg 后完整门禁 rc=0。当前 **proof_complete=false**，没有宣称 A≈Bopt 已完成。

## 本轮重试

1. 初次复制新版库遇到 pkg 内旧副本目录 0555 权限，未写入发布库；仅调整 work/pkg 副本权限后完成复制。
2. 首次新版 lowering 比较发现生成头版本注释不同，保存旧输出、审核仅版本/工具元数据差异后更新生成工件，后续逐字重放通过；没有手改 C。
3. 本地前置 r1 的 RVV original O0 / VLEN256 达到 QEMU 外层 180 秒限时（rc=124，无差分反例）；保留失败记录。未改源码、测试或限时，独立目录 r2 全部通过；异地同配置也通过。

---

以下为接续前的历史报告（其中旧版“当前”措辞以本轮记录为准）：

# c11 / MSG-11a：NEON 387 项闭合；整体 E1 仍未完成

已完整读取 MSG-11a 与 E1-COMMON，并按 C-031/C-024 的单对象、无地址回绕前提继续证明。**NEON 原始 goal 的全部 387 项 VC 已组装并通过 coqc 与递归 coqchk。尚不能宣称 A≈Bopt 已证明：RVV 三种 VLEN 的整核证书与最终等价性组合仍未完成。**

## 已建立的结果

| 证据 | 结果 |
|---|---|
| `runs/neon-c031-r1` | 新前提下实际 QCP 符号执行完成，387 项：374 个内核字段、13 个标量 helper 字段；B1 通过 |
| `runs/neon-c031-all-r34/status.json` | 同一冻结候选全部 374/374 内核字段编译成功，32 workers，每进程 16 GiB、外层 600 秒 |
| `runs/neon-c031-complete-certificate-r1/status.json` | 在上述同一原始 goal 上证明 13 个实际 helper 字段，组装原始 `VC_Correct` 和 387 项组合记录；coqc rc=0，组合假设白名单通过 |
| `runs/neon-c031-coqchk-r1/status.json` | 递归 coqchk rc=0，约 889 秒；未使用 `-admit` 或 `-norec`，进程限额 32 GiB/3600 秒 |

组合证书只依赖标准白名单中的 12 项 Coq/CNotation 环境假设，没有新增公理，也没有使用 `addr_of_arrow_field_inv`。完整命令、依赖、源文件哈希和输出均在对应 run 内。

这里声明的是所列 QCP/C 模型、内存前提和统一 intrinsic 合同下的 VC 与依赖闭合。它不是 ISA 证明，也未另建 C 操作语义的总终止定理；不能把 `VC_Correct`、有限差分测试或空的辅助引理假设报告单独写成无条件整程序正确性。

## 包与搬移复检

只复制 `pkg/` 到 `/tmp/c11-relocated-neon-complete-r6/pkg`，运行完整可用检查，生成目录为 `/tmp/c11-relocated-neon-complete-r6/replay`。没有复制 work/impl 或 work/runs。包内 525 个文件已钉 SHA256，静态存档中未发现原工作目录绝对路径。搬移运行的状态、源码、Coq .vo 与日志已归档到 `runs/relocation-neon-complete-r6/`，原执行路径和哈希保存在 archive.json；不复制编译器缓存。

**搬移复检已完成：374/374 字段、新的 387 项证书与递归 coqchk 均通过；根 rc=3、partial=true、proof_complete=false，仅因 RVV 三种 VLEN 证书和最终组合尚缺。异地 coqchk 用时约 786 秒。**

从 pkg 根目录复跑：

```sh
python3 proof/check.py --jobs 32 --run-dir /tmp/c11-neon-complete-replay
```

入口检查 canonical v1.6.2 库与源码 pins、合同变异拒绝、规则 lowering、策略可靠性，并重跑 native 原函数体差分；随后重新生成实际 NEON goal、重放 374 项、证明 13 项 helper、组装 387 项证书并递归 coqchk。

NEON 全部通过时，根 status 的 `neon_vc_correct` 与 `neon_recursive_check` 为 true。**根入口仍返回 3，partial=true、proof_complete=false**，因为缺少 RVV 证书及最终组合。`--preflight-only` 不执行 NEON 证明，亦只返回 3。说明见 `pkg/NEON-REPLAY.zh-CN.md`。

## 条件、源码及模型边界

- A、Bopt 冻结原版分别保存在 `pkg/impl/`，来源仍为 SALTy `be16280c7` 与 optimized-rvv-kernels `80feb4564`；没有读取工作树 `kernels/target` 作为 Bopt。
- 使用统一库 **v1.6.2** 与规则工具 **v1.19.0**，合同和发布模型未作修改。原 manifest、工具及源码哈希均在 ledger 中；仅省略未使用且携带原工作目录路径的 `v16_inventory.json` 元数据，原 manifest 保留并显式登记该例外。
- 唯一人工兼容补丁仍是已获用户签字的 `bh = bh;`，保存在 `pkg/manual-rewrites/`。重放检查 fuzz=0 与补丁前后精确差异。没有语义修复变体，也无新的待签字修改。
- C-018：输入与输出不重叠。C-022/XNN32 调用路径条件、步长字节对齐、输入完整可读/初始化窗口与输出 option-valued frame 仍按既定公共域，见 `pkg/spec/DOMAIN.zh-CN.md` 及 `audit/L1.md`。
- C-031/C-024：整个输入窗口属于一个 C 对象且不回绕；平坦模型显式加入输入跨度不超过 PTRDIFF_MAX、尾后一位地址可表示的数值条件。对象来源关系作为调用前提单列，不把数值不等式冒充完整 C provenance 编码。
- `ObjectWindow.v` / `RvvDomain.v` 已证明跨度关系及有效 stride。H>=2 时导出所用 input_stride 小于 2^63；**H=1 时仍允许任意 UInt64 范围内、满足既定对齐的 input_stride**，未加全局 IS<2^63 条件。此前高位 stride 问题已按 MSG-11a 解决，不再请求修改 intrinsic 库。
- 结论限定 LP64、little-endian、uint32 数据与所列库模型。RVV 要求 VLEN128/256/512 分别验证；当前没有任何已完成 RVV 整核计数可报告。

## 复用与新工作

复用了统一库、旧整数/安全/调用证明自动化、E2/E3 门禁结构，以及 W26 的几何和 phase 证明思路。328/374 个安全/调用字段主要由复用自动化解决，约占 88% 的内核字段；这是按义务条数衡量的重复劳动缩减，不是研发时间比例。

新工作主要是 C-031 跨度/有效 stride 引理、typed uint 值关系、两行及单行的阶段更新、末列 alias 的最终写入语义、option-valued frame 保持、字节↔uint32 内存桥接、实际循环字段以及完整证书/可搬移入口。所有新桥接都是已编译的 Coq 引理，没有私造 intrinsic 合同。

## 需要监督者继续的工作

从 **pkg 根目录**执行：

```sh
python3 proof/run_rvv.py --jobs 32 --qcp-timeout 14400 --run-dir /tmp/c11-rvv-c031-long-20261112-r1
```

这是 MSG-11a 后的 C-031 版本；单次长运行由监督者执行，见 `pkg/LONG-RUN.zh-CN.md` 与 `RVV-LONG-C031.md`。生成成功也只算 partial rc=3。指定长运行的 status 尚未提供；旧 rc=2 的错误 cwd 尝试、旧 20/30 分钟 timeout 与新 NEON 成功不能替代新 RVV 生成结果。

得到三个实际 goal 后，还需证明全部 RVV VC_Correct/调用闭合，构造共同最终观察与等价性组合，并从空目录、搬移后的包跑完整 E1 门禁至 rc=0。当前没有待裁定的新条件、待批准的源码修复或缺失的 intrinsic 库项。

## 重试与历史

- 原高位 stride 公式例子按监督者 C-031/C-024 裁定排除；库请求已标解决。
- safety16 原通用战术达到 600 秒，后由既有 stride 假设的直接矛盾证明闭合。
- r14 的 `xt_pointer_ring` 未定义源于运行中读取了不同版本片段；运行器现先冻结所有 `.vpart`，此类错误不记为数学反例。
- 3_3 原资源/地址搜索多次达到 600 秒；结构化拆纯条件后约 10 秒通过。保留所有超时记录。
- 12_2..12_10 的路径由既有低位/剩余高度条件判矛盾；曾在闭合后继续执行战术而报错，现已修正。
- 13 的重叠分支顺序曾被误读；最终按实际 Coq 树选择 H=1 无额外 input_stride 下界的分支，保持公共域。
- 原先 W=0 的差异仍是调用域外 L1 证据，不是本公共域内的不等价结论。

完整历史说明已保存为 `audit/REPORT-chronological-before-final-C031.md`；更早报告备份、所有 run/status/日志均保留，没有覆盖历史结果为新成功。
