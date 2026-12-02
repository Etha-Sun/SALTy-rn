# c12 f32-f16-vcvt：原版 C-017 条件等价

2026-11-12。已按 HANDOFF-c12.md 和 E1-COMMON 的最新要求完成：冻结原版 A 与冻结原版 Bopt 在 [VEKTO-C-017] 下逐位等价。原工作目录完整门禁和只复制 pkg 的独立路径搬移复验均为 **rc=0、partial=false、whole_pair_verified=true**，各 67 项门禁全部通过。两次验证绑定同一个 ledger：`bb9f623ed3a6839a64ee3fe002fd886cedcf5b18a9c4af810917a14972c85c63`，84 个包内源/工具文件受哈希检查。

| 完整运行 | 结果 | 时间 |
| --- | --- | --- |
| [c017-full-01](audit/runs/c017-full-01/status.json) | rc=0 | 2141.27 秒 |
| [c017-portable-full-01](audit/runs/c017-portable-full-01/status.json) | rc=0，只复制 pkg | 1707.09 秒 |

搬移实际在 `/tmp/c12-c017-portable-4onujjrs/full-run` 执行。归档保留原始 status、命令、日志、生成目标及证明对象，仅省略 Zig 缓存；归档本身不是另一次验证。驱动记录见 audit/c017-portable-driver.json。两次完整运行均未超过两小时。

## 结论与条件

原版仍不等价：batch=4、输入位模式 `0x7fc00000`，A=`0x7e00`，Bopt=`0x7c00`。正负 qNaN/sNaN 属于同类 NaN→Inf 问题，保留为 Bopt 的 NaN 处理缺陷及主结果。C/QEMU 本轮两次完整门禁都重新执行冻结原函数体和真实 lowering 产物，22 个配置、每配置 4566 个元素；所有观测差异均在 NaN 输入上。有限测试不替代形式证明。

[VEKTO-C-017] 来自用户在 HANDOFF-c12 的明确裁定，不是来自 XNNPACK 调用路径的不可达性结论。L1 的代码/哈希证据仍表明 NaN 可达。合同采用 `c12_no_nan(F)`：所有逻辑输入非 NaN。正负无穷、次正规数、正负零和全部有限值均保留；不另加有限值条件或 C-017b。params 未被本 kernel 读取。

[VEKTO-C-018] 输入输出分离；A 另需三个任意可读 padding float，仍以 mixed_full 的未定义后缀表示，不要求 padding 非 NaN。输出观察为 uint16 精确位。RNE、FPCR=0/frm=0、sizeof、地址范围与 `-ffp-contract=off` 等前提仍显式保留。

## 实现、证明与可信边界

A/Bopt C 源码零修改，提交和 SHA256 由 ledger 冻结。Bopt 的 FMA、向量化、预载/排空流水与 VL 选择均保留。V-002 源码、补丁及其旧证明包已移至包外 audit/history-v002；work/V-002.REVIEW-ONLY.patch 和旧运行记录也保留。V-002 的历史通过记录不计入当前结果，pkg 不含修复变体。

统一库 v1.6.2、规则工具 v1.19 均钉住哈希，没有自建或修改 intrinsic 合同。NEON 解析声明只机械选取冻结 A 实际调用的 intrinsic；combine/ext 同址重载仅按原有参数不相同证据排除，不改变默认合同。C 兼容 lowering 全由规则工具生成，没有需签字的人工 C 改写。

每次完整运行均从源码重建共享模型、NEON 692 个实际义务、RVV 三配置各 203 个实际义务、比较器三配置各 23 个实际义务，共 1370 个函数义务，并编译各自严格 `VC_Correct`。A、B 各证明自身的全输入功能模型；`spec/BlockEquality.v` 的条件定理在 c12_no_nan 下连接两模型，`spec.c` 比较器显式要求并传递这个前提。`SpecWitness.v` 给出条件域及 VL 选择的纯见证；空间资源仍是显式 SL 假设。零输入实例在 C/QEMU 中执行。

门禁还逐 token 比较双侧每个 With/Require/Ensure/函数签名并拒绝八类合同变异，检查实际 store payload 与模型逐字对应、调用闭包和 B1。B1 仅扫描文本 points-to/struct-undef 地址，不检查数组谓词。所有策略和函数依赖报告均经 STANDARD 白名单审计；没有新增公理、Admitted、addr_of_arrow_field_inv 或战术级 timeout。

本结果是 QCP C 级部分正确性，不是编译器到真实硬件的无条件程序正确性或终止性证明。RVV 固定 VLEN128/256/512，SEW=32、LMUL=8，量化满足 vsl_ok 的 VL 选择，保留任意寄存器尾部；不宣称任意硬件 VLEN。编译器、intrinsic 语义和 lowering 对应关系仍是明确边界。

## 复用、成本与重试

复用前任的 A 侧全部证明、数值桥、数组策略、真实 payload 连接方法、比较器和门禁框架；在原版 Bopt 上去掉 NaN 修复对应模型步骤，迁移少量义务脚本并增加 C-017 条件连接。复用依赖追溯到统一库、旧 f32-f16 包及 W22/W19 等模板。未做有/无复用工时对照，不虚报节省比例。性能本轮未另测，运行 kernel 源码没有改动。本回合原始 token usage 未由工具暴露，不能精确填报；命令时间保存在各 status 中。

开发失败均保留：升级库后，无关 tuple parser 声明曾触发 X-C 后检查，筛选实际调用声明后 lowering 通过；models-01 的原版桥遗漏 u32 取模消去，按已有范围引理补齐后 models-dev-02 通过；rvv-dev-01/02 暴露析取分支及两项输出拆分脚本适配问题，复用旧专用证明后 leaves-03 通过；spec-dev-01 因新增义务集合 fail-closed，spec-dev-02 因对应空间目标需要展开 aux 而失败，spec-dev-03 通过三个配置。开发阶段曾复用已编译依赖，仅作诊断；上述两次完整门禁均重新编译全部依赖，不继承开发通过标记。

旧 V-002 的历史门禁、失败与搬移记录保持原有 provenance，不作为本次证据。当前没有需要监督者裁定的新条件、新公理、intrinsic 或工具缺项，也没有超过两小时需代跑的命令。未提交 git，未修改其他仓库文件或题目（/tmp 仅用于独立搬移复验），未读取 kernels/target。

## 复验入口

仅复制 pkg 到任意路径，在 ledger 钉住的外部只读环境存在时，从空目录运行：

```sh
python3 proof/check.py --jobs 32 --run-dir <empty-directory>
```

批配置为 32 workers；每个 coqc 有有限外部墙钟和内存上限。`--evidence-only` 及单独证明阶段保持部分结果语义，不返回完整通过。包内路径相对自身，规则工具通过其原有 RVV_PTR_LOWER_REPO 接口定位钉住的外部环境。
