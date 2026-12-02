# c29 s8-vclamp 验收报告（2026-11-29）

## 结论

**主结果仍为原版 A≠Bopt；条件域的 C 层部分正确性和逐字节输出等价已通过完整门禁及仅复制 pkg 的搬移复检。** 两次入口均 rc=0、passed=true、partial=false、whole_kernel_verified=true。未修改 A/Bopt，无修复变体，无新公理。

三个 RVV profile（VLEN128/256/512，SEW8、LMUL8）各比较2340个冻结原版调用：432个不同，1800个 lo≤hi 调用均相同。反例为 n=1、input[0]=0、lo=1、hi=0，NEON输出1、RVV输出0。A 的短尾先 min 后 max，Bopt 先 max 后 min。该反例属于已有 clamp 顺序问题，不登记新 bug。

## 条件与范围

- [VEKTO-C-018] 输入与两个输出分离，参数资源也以分离合取保留；不覆盖原地调用。
- [VEKTO-C-019] 有符号字节 lo≤hi。
- [VEKTO-C-candidate] 原始 int32 参数字段在 [-128,127]。依据 XNNPACK commit 867d5a344790802ee067be62f572c2e2722bf6fb 的 benchmark/XNNPACK/src/microparams-init.c:785–795：init 接收 int8_t 上下界，791行检查严格次序，793–794行扩展到 int32 字段。证明另外覆盖相等上下界。此候选条件单列，不把任意原始 int32 次序等同于转换后的字节次序。
- 0<batch≤PTRDIFF_MAX；输入有 batch+7 可读字节，输出各有 batch 字节的存储资源；64位、小端 C/QCP 模型。可读范围只作源码分析，未做触发内存异常的实验。

RVV 选择函数 vf 对所有满足统一库 vsl_ok 的选择普遍量化；具体非空 witness 用 min(remaining,VLEN)。结果依赖统一 intrinsic 合同、QCP C 模型与 lowering 规则。未声称独立证明硬件指令实现或整体终止性；有限 QEMU 测试不是证明。未测性能。

## 新鲜证据

完整运行：

```sh
python3 pkg/proof/check.py --jobs 32 --repo ../../../.. --run-dir runs/lib174-final-01
python3 /tmp/c29-lib174-relocated/pkg/proof/check.py --jobs 32 --repo /srv/home/yuechunsun/tools/lean --run-dir runs/lib174-relocated-final-01
```

第二条仅复制 pkg 到仓库目录树之外，不复制 work/impl。环境由 --repo 指定，包内工具使用钉住的完整 vendor 副本。两次均从空 run 目录开始，分别用时 406.4s、378.0s。完整命令、每个子进程 rc、外部 timeout、内存上限、RUSAGE_CHILDREN 资源及日志路径均在各自 status.json；资源值是累计子进程峰值记录，不冒充每进程独立测量。

函数体义务共 364 个，每个单元均组装为 VC_Correct；不是仅编译 goal 或抽样义务。

| 单元 | 已证义务 |
| --- | ---: |
| neon | 148 |
| rvv128 | 38 |
| rvv256 | 38 |
| rvv512 | 38 |
| spec128 | 34 |
| spec256 | 34 |
| spec512 | 34 |

B1 扫描：[434, 2189, 0, 7]（VC定义数、LHS原子数、重复地址VC数、文件数）；定义数含辅助拆分，与接口字段数不同。

完整入口包括：冻结源 Git blob、package清单、统一库/环境身份校验；合同一致性与变异拒绝（46项）；调用闭包；全部7单元的符号执行、goal类型检查和证明；所有实际接口字段及策略的 Print Assumptions 白名单检查；具体 C witness；原版、lowering产物和真实比较器函数体差分；34组 intrinsic/model 比较（共 10233 例）及34个反向校验。copy 辅助使用工具生成的原函数体。两次完整入口均重跑差分，未复用开发成功日志作为最终证据。

假设清单见 assumptions-audit.log 和 status.json 的 assumptions 字段，仅出现标准白名单内容；不使用 addr_of_arrow_field_inv。每个 coqc≤32GiB、QCP≤64GiB，有限进程外 timeout，无战术级 timeout。开发 jobs8，最终 jobs32。

## 身份、复用与新增

冻结源码均匹配 pairing-raw.json：A blob 9da8146e3a848db924a7f8425e1b49701bbae1a0；Bopt blob f39dc3fcfb4478c5353bc9e6d771d36c41c4b877；harness blob 4304568bc563073f3ad600a191e2625cb9e9ab98。统一库只读 v1.7.4，MANIFEST-v174.json、SHA256SUMS-v174、合同和模型均钉 SHA256。规则工具完整 vendor v1.23.10，NEON78处/RVV10处转换，生成器检查去注解后的函数 token 身份。编译前提为 -O2 -static -ffp-contract=off。

复用旧 s8-vclamp 的顺序/尾部数学设计、W12的字节观察与C-019分析、c14/W22的数组策略及门禁结构、W13/W19的数组抽象办法。未采用旧 intrinsic 合同、旧修复代码或旧通过日志。新增 clamp/切片/尾部/流水证明、经证明的地址及数组策略、桥接比较器与具体 witness、完整可搬移门禁和差分 harness。复用避免重建反例分析及基础数组证明，但节省比例没有受控测量，不虚构百分比。

## 重试及审阅事项

v1.7.3 缺的3个RVV合同已由监督者在v1.7.4解决，历史证据见 history/lib173。开发失败包括 Zig CPU 参数不匹配、csimpl 过慢、地址及 sizeof 归一化、NEON尾部空资源、RVV输出拆分，以及 witness 局部数组匹配。均通过调整证明工件/已证明策略解决；witness 曾出现同长数组交叉匹配，已改为共享地址匹配并全新生成目标，错误目标没有用于验收。开发阶段固定返回3；入口异常或完整门禁失败返回1；selected/probe等诊断结果不作为最终门禁。

无需新增 intrinsic、源码修复或人工兼容改写审批；候选参数范围供监督者按统一流程登记。所有改动限 work/ 和 /tmp，无 git commit，无外发消息。token/API费用没有可用精确字段，记未知，不记0。最终运行目录及搬移副本保留供审查，当前无遗留运行任务。
