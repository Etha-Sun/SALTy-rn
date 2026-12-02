# qs8-vcvt：原版反例与修复变体

原版 A（NEON）与 Bopt（RVV）不等价。BOPT-005 包含两处可达差异：将 multiplier 左移后截成 int16，及在加入 output zero point 前提前饱和到 int8。反例、XNNPACK 调用依据与真实初始化路径见 `cex/L1.md`；反例由真实 C kernel 在 QEMU 7/11 上重现。

`variants/Bopt_fixed-BOPT005.patch` 对冻结 Bopt 作最小语义修复，标 `[VEKTO-V-候选]`，按 MSG-03c 进入监督者预审。门禁用 fuzz=0 应用补丁并逐字核对变体，然后通过固定版本规则工具 lowering。原版源码保持不变。

从本目录运行：

```sh
python3 proof/check.py --jobs 32 --run-dir /tmp/qs8-vcvt-fresh
```

运行目录必须为空。仅当所有阶段通过时返回 0；选择部分义务的开发运行返回非零。每个 Coq 进程有外层时间和 32 GiB 内存上限，无战术级 timeout。成功运行的 `status.json`、各阶段命令、生成的实际 VC、每个义务与 `FinalCheck.v` 均保存在运行目录。

证明目标是统一 intrinsic v1.6 合同下，A 与 Bopt_fixed 的 C/QCP 部分正确性和输出等价，分别覆盖 RVV VLEN 128/256/512。两侧都产生同一个逐字节参考列表。参数域来自 XNNPACK init：输入/输出 zero point 在 [-128,127]，multiplier 在 [1,32768]。输入按 int8 列表建模，batch>0；A 尾部需要末端额外 7 个已初始化可读字节。合同还列明地址容量和分离资源，采用 `[VEKTO-C-018]` 输入、输出互不重叠；组合调用的两个输出也分离。

这些证明不涵盖原地调用、终止性、编译器或完整 ISA 精化、任意硬件 VLEN、性能。intrinsic 模型与 native 指令的一致性有门禁中的差分证据；不是另一个无条件程序正确性定理。witness 证明从实际 caller VC 提取的全部纯前提和具体输出；真实 C 回归提供实际初始化及分离存储的执行证据，不声称构造了所有 ABI 参数下的 QCP heap witness。

B1 扫描复用监督者模板，检查文本地址相同的 points-to 与 UndefStructPred；该扫描不覆盖数组谓词间的任意语义重叠。所有 VC 另由 Coq 实际闭合，假设必须属于钉住的 STANDARD 白名单，禁止 addr_of_arrow_field_inv。


包可整体复制到不同目录。存档 bridge/spec 的包内引用均为相对路径；只有 run 目录中的实际 QCP 输入绑定当前位置。仓库根目录、统一 intrinsic 库及外部工具链依赖从 ledger 读取，仍需同一台服务器上已配置、且哈希匹配的证明环境。脚本不根据包的父目录层数推算仓库位置；编译缓存也写入本轮 run 目录。启动门禁检查存档相对引用，随后完整重放所有证明。
