# qs8-rsum E1 证明包

冻结原版 NEON A 与优化 RVV Bopt，目标是在 VLEN=128/256/512 分别证明共同输出 `Init + sum(input[0:n])`。只有完整门禁的 status.json 同时记录 passed=true、partial=false、rc=0 时，本次运行才建立该结论；哈希封印或局部编译不代表验证成功。

采用 C-004：`0<n<=2^24`、`Init-128n>=INT32_MIN`、`Init+127n<=INT32_MAX`；采用 C-018 的输入输出分离。输入资源包含 n+15 个任意已定义有符号字节，以覆盖 A 的尾部可读范围。params 非空且内容未读取。两侧源文件保持冻结，未使用修复变体。

仅证明这些 C 级合同和统一 intrinsic 合同下的 QCP 部分正确性；硬件指令到合同的精化、任意 VLEN 和终止性不在本包结论中。RVV 的 vsetvl 使用库允许的选择函数，不把其选择限为 min(AVL,VLMAX)。

配置好外部 QCP/Coq、统一库 v1.7.4、Zig 和 QEMU 的仓库后，可在任意路径运行：

```
VEKTO_REPO=/path/to/provisioned/repo python3 proof/check.py --jobs 32 --run-dir /path/to/empty-run
```

run 目录必须不存在。包内 lowering 工具固定在 tools-vendor；门禁只调用该副本。所有生成物和日志进入 run 目录，status.json 保存命令、退出码及资源统计；任何失败或未完成阶段均不能返回0。ledger 的 release_ready 只表示输入哈希已封印，不表示证明成功。

数学证明位于 spec/coq；函数体证明位于 proof/checked；三条资源策略由 StrategyCheck 检查。build_* 开发阶段即使成功也返回3并标记partial，只有完整 check.py 可以给出整包成功。

复用：旧 qs8-rsum 数学分块思路、c09 的资源/门禁/witness结构、W13 的资源战术。统一 intrinsic 合同直接引用只读库，包内没有重定义。估计复用节省约三分之一手写工作，属于主观开发估计，无受控成本对照。
