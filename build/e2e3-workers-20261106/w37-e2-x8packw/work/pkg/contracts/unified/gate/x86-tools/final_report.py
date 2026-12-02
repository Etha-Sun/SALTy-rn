p = 'REPORT.md'
t = open(p).read()
t = t.replace('# w30-intr-x86 报告（第一阶段：盘点、不一致清单、设计说明）',
              '# w30-intr-x86 报告（第一阶段 + 第二阶段）\n\n**第二阶段结论（最新，监督者 01:40Z 之后）：完成。** 完整 `check.py` 从空目录运行 rc=0（见第 7 节）。第 0–6 节是第一阶段的原文，数字以第 7 节与 `status.json` 为准。', 1)
a = t.index('进行中：**交叉核对**')
b = t.index('## 6. 文件清单')
new = '''**交叉核对已完成**（`lib/x86/xcheck/`，报告 `REPORT-xcheck.md`）：12 个包、220 个引理文件，**全部编译通过**，其中自动证明 169、手写证明 51（`manual/`）；没有 PENDING 项、没有 Admitted；`Print Assumptions` 只出现白名单里的标准公理。类别：等价 120、内存合同 78（加载 33、存储 45）、NaN lane 反例 19（W07 2、W08 3、W09 4、W10 4、W27 6，witness 为 0 与 0x7FC00000）、W02 `mul` 属于库关系（member）、W16 库关系蕴含包关系（rel-in，W16 的合同忠实）、未定义位 1。另有两类**前置条件不一致**发现（语义无误但互不蕴含）：W09 `_mm256_slli_epi32`、W07 `_mm_srli_epi32/epi64` 的合同对计数 `int a1` 没有下界，包的 Coq 函数在 a1<0 时变成反向移位，硬件（以及库）给 0；反例写在对应 manual 文件里，等式在库的前置条件 `0 <= a1 < 256` 上证明；W09 `_mm256_load_ps` 合同缺 32 字节对齐前提。

**最终命令、退出码、运行目录：** `python3 lib/x86/check.py --jobs 32 --run-dir scratch/run5`（日志 `logs/check_run5.log`，`scratch/run5/status.json` 记录完整命令行），**rc=0**，约 9 分钟（2026-11-10 03:57–04:06Z）。gate：G0 环境记录；G1 生成的库与入库文件逐字节相同；G2/G2b 库编译、无 Admitted/Axiom/Parameter/admit；G3/G3b QCP 前端在两种变体配置下解析合同头、生成的 goal 对 X86Lib/CommonLib 编译通过；G4 寄存器级 86 个函数、30600 例、243000 次观察（gcc/clang 的 -O0/-O2/-O3，含 load 折叠上下文），Coq 逐比特/关系成员证明；G5 内存类 2640 例（保护页、框架检查）；G6 通用辅助库（执行原 `unaligned_store_u16/u32` 函数体，954 例）；G7 负对照（篡改一个硬件数据必须使 Coq 检查失败）；G8 交叉核对（包的 Coq 库由原包文件逐字节复制后编译）；G9/G9b `Print Assumptions` 白名单；G10 覆盖。库文件 sha256 在 status.json 的 `lib_sha256`。

**重试记录：** 本轮第一次完整运行（run1）因 G3 的预处理文件名含 `.`（Coq 拒绝）与 `Print Assumptions` 解析把 `Warning:` 行当成公理而失败，修正门禁脚本后重跑；run3 因 XLane.v 里一个残留的 `admit` 策略被 G2b 拦下，删除后重跑（run4 又因 G9 解析问题失败，run5 通过）。子任务（交叉核对手写证明三组 + 整核 NaN 差分）在本轮内全部完成，没有依赖进程退出后的后台作业；最后确认无残留 coqc。

**监督者裁定的落实：** 32 位 cell 偏离写入 DESIGN 6b；`-ffp-contract=off` 前提写入 DESIGN 6b（x86 融合乘加类合同，以及分开的 mul/add 合同）；Hsz 实测结论写入 DESIGN；整核 NaN 差分结果保留在 `e2e/REPORT-e2e.md`，不扩大范围；通用辅助库在 `lib/common/`。

**未做 / 已知局限：** (1) 差分只在一台 AMD Zen 4、gcc 11.4 与 clang 20.1.2（zig）上做，没有 Intel，没有 -O3 之外的其他版本；(2) `-ffp-contract` 前提只在 DESIGN 里写明，库的 check.py 没有检查使用方的编译命令行（那是各包门禁的事，需监督者安排）；(3) shim 头与规则工具配置未落地（裁定 8，由监督者安排）；(4) 库函数与硬件的关系是差分证据，不是证明。

'''
t = t[:a] + new + t[b:]
open(p, 'w').write(t)
print('ok')
