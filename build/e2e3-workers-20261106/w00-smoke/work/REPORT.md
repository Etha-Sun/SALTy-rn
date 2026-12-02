# 冒烟测试报告（w00-smoke）

**结论：冒烟通过。** coqc、zig 交叉编译和 qemu-riscv64-static 运行都成功，没有做证明。

## 命令与输出

运行目录：`/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w00-smoke/work`

1. coqc 版本

```
$ /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh coqc --version
The Coq Proof Assistant, version 8.20.1
compiled with OCaml 4.14.2
```

2. 交叉编译 `hello.c`（riscv64-linux-musl，静态），然后用 qemu 运行

```
$ T=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools
$ $T/ziglang/zig cc -target riscv64-linux-musl -static hello.c -o hello
（无输出，rc=0）
$ $T/qemu-riscv64-static ./hello
hello from riscv64
$ file hello
hello: ELF 64-bit LSB executable, UCB RISC-V, RVC, double-float ABI, version 1 (SYSV), statically linked, with debug_info, not stripped
```

## 说明

- 这次运行覆盖了本报告早先的版本。早先版本记录的是 Bash 沙箱初始化失败，当时所有命令都没有执行。这次沙箱正常，早先的"失败"结论作废。
- 本次第一次尝试时，把命令串联并带 `$T`、`$?` 展开的写法被工具拒绝（提示 `Contains simple_expansion` 和 `Contains brace with quote character`）。命令没有执行，我改成单条命令重试，没有改变任何测试内容。上面 `$T` 写法只是为了方便阅读。实际执行的是完整路径。
- 没有修改 `work/` 以外的文件，没有 commit。
