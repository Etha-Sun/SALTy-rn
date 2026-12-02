# MSG-41 证明侧 vl 上下文修复

本修复只改变 RVV 被证单元的证明注解。冻结 impl、spec、统一 intrinsic 合同、C-017b/C-018，以及 out_state/row_state 的定义含义均不变。原版 NaN-bit 不等价仍是主结果。原 12 个反驳继续保存在 gemm-generation-blocker/，只适用于修复前已绑定的 raw Goal。

## 改动及其依据

`rvv_functional.py` 的可选 `vl_context` 模式在 16 个内层循环不变式中显式保留 `0<=vl && vl<=8`；8 个已有循环体 Assert 从该不变式生成，也保留这些事实。它们由原有主循环 `vl==8` 或尾循环 `0<nc && vl==min(nc,8)` 推出。完整重生成产生的建立/保持 VC 仍必须逐项正向证明。

在 20 个主循环 store 的 which 注解中加入已有的 `vl-8==0` 上下文。30 个 store-close 的结果保留 vl 范围；4 个尾部 progress which 的前件显式携带 `0<=vl<=8`。没有删除 which 注解，which 总数仍为 398，也没有改动 VC_Correct 的生成方式。

10 个 output-close 疑点都位于主循环第二个 8 列分块：49、53、57、61、163、167、171、267、271、361。`out_state_close` 需要 off 不超过当前行已完成前缀。该处 off 为 p+8，当前行由第一次写入推进到 max(p,p+vl)；原独立 which 只有 0<=vl<=8，不能推出所需关系。保留实际上下文已有的 vl=8 后可以证明。这 10 项没有被冒充为新的 C 反例或正式反驳。

## 小单元验证边界

`diagnostics/msg41-vl-context/` 从修复后完整注解逐项投影 30 个 store-close 与 8 个 progress which，每路 38 个函数、190 个实际原生字段。寄存器数组地址统一推广为逻辑参数 R；其余 which 注解逐字保留并记录源注解 SHA。小单元用 Assert 从旧上下文的 vl==8 或 vl==min(nc,8) 建立新增范围，检查这些新义务；并非仅假设新范围后证明 which。

每路都检查全部原生字段和包含两个策略接口的完整 VC_Correct，再逐字段独立检查原生类型和 STANDARD。独立重放入口会从空目录重新编译 helper、原生 Goal、所有字段、完整接口和审计；`--regenerate` 还以每路 64 GiB/900 秒重新运行这些小单元 QCP 并要求 raw Goal 字节相同。该验证的**完整 kernel 字段 credit 为 0**。

```sh
python3 proof/replay_gemm_vl_context_scope.py --jobs 32 \
  --models-dir <checked-models-directory> --regenerate --run-dir <empty-directory>
```

数学模型可由同包的 `proof/models.py --jobs 32 --run-dir <empty>` 构建。小单元的字段和完整接口均从本包源码编译，不导入旧 GEMM/IGEMM 实际字段常量。

## 完整目标与监督者重生成

`gemm-vl-context-generation-targets.json` 钉住注解生成器、相关准备/门禁脚本、冻结输入/合同、各路修复前后 unit SHA，以及小单元的重放/审计证据。旧 R58 manifest 和旧 raw Goal 不覆盖、不修改。`check_gemm.py --vl-context` 只做严格 lowering、准备与绑定预检，返回 rc3。

`--regenerate-vl-context --supervisor-long --vlen <VLEN>` 才运行完整目标。它沿用 sup192 wrapper 的两处受控修改：开放 192 GiB 选项，并把实际 prlimit 改为请求的字节数。真实 QCP argv 必须含 `--as=206158430208`；仅在监督者长命令中执行。worker 没有运行 192 GiB QCP。

完整长命令在工作区 REPORT.md 的 MSG-41 节。每路使用不同新目录；已有目录必须改名。命令成功生成仍返回 rc3，记录新 raw/unit SHA、原生字段列表、真实 argv 和运行状态。**不能**把旧 R58 的 400/2490/2478 或小单元的 190/路继承为新完整目标的通过计数；新 raw 需要重新绑定、正向证明并审计。公共调用链、整包门禁及封存均继续等待这些步骤完成。
