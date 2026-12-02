> 已完成：`runs/final-msg03c-02` 完整门禁 rc=0，893 个字段及七个完整模块通过。最终结论、条件和复现命令以 `REPORT.md` 为准；下文保留规划历史。

# v1.6 续做状态（2026-11-12 UTC）

已完整读取 MSG-03b-v16.md 及最新 E1-COMMON。统一库切换并钉住 v1.6；原版声明缺口全部补齐。已继续原版 C/QEMU、L1 及公共数值模型桥，不再因 v1.5 缺项停止。实际 lowering 的 R21/R32 会复制 vext_s8 重复输入，当前不需要 same 合同。后续阻塞为生成 BOPT-004 语义修复的规则路径，详见 REQUEST-TOOL.md。下面保留首次计划作为历史。

# c15 qs8-vlrelu 计划与复用评估

日期：2026-11-11。工作分支 `vekto`。只写本 work 目录，不提交、不改其他本地工作。完整读取 BRIEF 和 E1-COMMON；采用 BRIEF 最新流程：计划后直接继续，遇共同要求明确的停止条件才停。统一库 v1.5，规则工具源码确认版本 1.18.0。

## 差异和反例

A 每次处理8个字节，用 `izp-x`、负 multiplier 和 SQRDMULH；尾部加载8字节，再按4/2/1字节存出。Bopt 用 e8m4/e16m8，最大64/128/256 lane，保留三阶段流水线，用 `x-(int8_t)izp`、直接窄化的 multiplier 和 vsmul RNU。

BOPT-004 已有历史原程序反例：n=1，x=1，izp=ozp=0，pm=32768，nm=16384，A=127、Bopt=-128。负分支 x=-1、pm=256、nm=32768 时方向相反。历史证据在 research/bugs/bopt/BOPT-004-qs8-vlrelu-multiplier-narrowing.zh-CN.md；本轮尚未重跑 QEMU。

L1 初查：本轮直接读取 benchmark/XNNPACK/src/microparams-init.c:674–704，真实 init 明确允许 pm=32768、nm=32768；不能排除该边界换取证明。完整 operator 调用链沿用历史记录作为待复核线索。A 无条件取负 INT32_MIN 有 UB；Bopt 原版没有该取负。旧包的“两侧取负修复”针对历史 RVV，不能误认为当前 Bopt 也有同样表达式。

旧包全 int32 参数域与真实 init 域不同。Bopt 提前将 izp 截成 int8 也是全域证明必须处理的差异；不得不经说明继承旧包等价结论。拟保留原版不等价为主结果，另建有独立标记的修复变体。

## 复用

- 统一库：必须使用 v1.5，不复用旧包 intrinsic 合同。已将库 manifest 哈希和逐 intrinsic 声明审计记入 intrinsic-audit.json。
- 旧包 qs8-vlrelu/proof/coq/Model.v：qcv_seed、qcv_shl7、qcv_neon_qrdmulh、qcv_rvv_clip15 等数值模型；LreluModel.v 的分支和逐 lane 关系。需要新桥接到统一库，旧的字段式证明不直接迁移。
- 旧包 README、repair 及 native evidence 供 INT32_MIN 问题和可读 padding 分析参考，不继承运行信用。
- W22 pkg-v3/proof/check.py：复用门禁设计（完整/partial 状态、合同比较和变异负控、QEMU 重跑、调用闭包、空目录构建），需改成当前 kernel 依赖，不能直接运行其 f32 转换门禁。

预计可省去数值模型从零构造和门禁设计；没有受控时间基线，不声称量化节省比例。库补齐后的完整整核运行若估计超过2小时，交监督者执行。

## 缺口与执行顺序

1. 已完成原版源码、复用图、旧包模型入口、模板门禁和统一库覆盖审计。
2. 发现停止条件：NEON 至少5个独立运算合同缺失，另有 vmov 别名待确认；RVV 原版12个所需声明在全部三种 VLEN 合同头均缺失。详情见 REQUEST-INTRINSIC.md。按共同要求先停，不自己补合同。
3. 补库后做第二阶段 a：未修改原版配真实 init，在 AArch64/RV64 QEMU 三种 VLEN 复现反例，覆盖 n=1/7/8/9 及 VLMAX 邻域、流水线多块；代码分析确定可读范围，不做保护页实验。复核 L1 调用链并记录依据。
4. 第二阶段 b：只能由规则工具生成兼容/修复 C；若规则不能表达修复，按工具缺规则停止报告。修复方案候选为恢复差及倍率方向，同时避免 INT32_MIN 取负 UB；修复后重新核查全部 int32 参数的语义，不能只修32768便宣称全域等价。
5. 包结构为 pkg/{impl,spec,proof,ledger.json}；intrinsic 只引用钉住的统一库。合同逐字比较+变异、difftest重跑、反例C/QEMU、工具身份、函数体执行和编译前提全部进入门禁。C-018 标记为 [VEKTO-C-018]；不新增公理，不缩 spec。
6. 从空目录 `python3 pkg/proof/check.py --jobs 32 --run-dir <空目录>`；每个 coqc 有 timeout 和不超过32 GiB的有限内存预算，按依赖调度，完整成功才 rc=0。当前还没有该脚本或可验收包。
