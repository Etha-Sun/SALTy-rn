# E1 qu8-rdsum 原版 C-005 条件证明包（尚未验收）

目标：冻结原版 NEON A 与最终优化原版 Bopt；RVV VLEN128/256/512。输入域包括已裁定 C-005（rows<=2^24）、C-018 及公共模板中的可读范围和 zero 条件。观察是每个 u32 输出元素精确相等，逐列和加初始输出按2^32取模。

没有使用 V-005 修复。compatibility/ 中只有已获用户签字的一条 channels 自赋值补丁，门禁从原版经钉住工具重放，再 fuzz=0 应用并核对哈希。

`spec/public-contract.template` 是三个 profile 的共同合同模板。`spec.c` 是 VLEN128 的存档公共入口；另外两个 profile 由同一生成器实例化。`spec/compare.inc` 是证明入口与真实 ISA 差分共同使用的比较器函数体。

在配置过 QCP/Coq、统一库、Zig 与 QEMU 的外部环境中运行（所有新产物进入指定空目录）：

```sh
VEKTO_REPO=/path/to/configured/repository python3 proof/check.py --jobs 32 --run-dir /path/to/new-empty-run
```

仅复制 pkg 后，同一命令通过 VEKTO_REPO 找到外部只读环境。pkg 外的 worker 文件不是输入。每个 Coq 进程有有限外层时限和内存限制；不使用战术级 timeout。

已钉住规则工具 v1.21.0 和统一库 v1.6.6。原版 A/Bopt 在三个 VLEN 下的完整证书均已冷编译通过：NEON 各525/525、RVV 各99/99、公共入口各14/14，typed Final、标准假设白名单、witness 和链接全部通过。完整门禁实际 rc=3，唯一失败项是发布 common 检查器要求的 libm 哈希与当前系统不符；尚无完整搬移门禁 rc=0。未修改或绕过发布 pin；仅复制 pkg 的源码及签字补丁重放已通过。

已建立的结论范围为 QCP 平坦地址 C-shim 部分正确性，不包括终止性、ISO C 对象/指针精化或真实编译器/ISA 端到端精化。性能未测。
