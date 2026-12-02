# c17：NEON R52 已解除；RVV 整核 QCP 信号11待定位

使用库 v1.6.1、规则工具 v1.19.0。A 的 tuple 分量/整 tuple lane 操作已由 R52 成功处理（37 rewrites）；Bopt64、Bopt_fixed58 rewrites。40配置原件/生成体完整状态差分通过。旧 R31 请求关闭。Bopt_fixed 语义修复已按 MSG-04b 实现，无需另补语义修复规则。

当前阻塞是完整 RVV QCP 原生进程异常。冻结复现目录：`runs/rvv-full-01`（相对本 work），各目录保留 kernel.c、生成合同、策略、命令、stdout/stderr、status。库1.6，工具1.18生成体；VLEN128/256/512分别1083.843、1089.461、1071.837秒后 rc=-11，不是外层超时，未生成完整goal。32workers，单进程32GiB AS、1800秒。没有据此记证明通过或虚构VC分母。

当前版本复跑命令（从本 work；当前包为1.6.1/1.19）：
```
python3 pkg/proof/rvv_qcp.py /absolute/empty/run-directory
```

当前 `runs/rvv-v161-stack-01` 的128位有监测复现也以rc=-11结束：1256.459秒，32GiB AS、256MiB stack、1800秒外层限制；采样峰值RSS 444516KiB、VM 446776KiB，无完整goal。并未接近32GiB AS限额；增大stack没有解决异常。资源采样和最终状态在v128/。这仍不能直接确定根因为库、栈或策略。

仓库 QCP-006 的外层 do / 带Inv的for / 后继if形状与本核相似，但同源未确定。已检查12处Inv的活变量，不能据此宣称排除了QCP-007。优先请求工具维护者定位或以确定性规则提供兼容改写。

为预审准备的人工候选在包外 `manual-rewrites/`：在两个 NC2 for 后、odd-NC if 前各插入 `n=n;`。README给出普通已初始化非volatile局部同值赋回的等价说明，补丁与哈希可审查。它没有加入pkg，也没有正式证明信用。隔离诊断 `manual-rewrites/qcp-diagnostic-01` 只修改冻结故障输入的这两条语句，最终结果为1800.248秒外层超时（rc=124），无完整goal；故不能声称它已修复当前异常。该候选另有9配置×2520例完整状态差分通过（manual-rewrites/qemu-review-01），仅为审核证据。若人工采用，按 E1-COMMON“QCP崩溃的人工兼容改写”要求，需监督者预审、用户签字；现有语义修复授权不覆盖该兼容补丁。

不修改统一intrinsic合同，不弱化全状态post，不限制奇偶NC，不以输出清零排除原版反例。原版反例及参考模型负结果、Bopt_fixed、策略可靠性和QEMU证据已继续完成；完整源级VC仍无信用。
