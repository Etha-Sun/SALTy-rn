# c07 QCP 工具阻塞：unsigned64 → signed64 转换

状态：已缩出最小复现和成功对照；未修改工具、未绕过转换、没有新增输入条件或公理。

MSG-02h要求A_fixed和Bopt_fixed均采用ptrdiff_t计数。当前LP64目标size_t为64位无符号、ptrdiff_t为64位有符号。QCP表示该ABI时使用unsigned long long/long long；其成功对照的goal明确使用Int64及INT64_MIN/INT64_MAX。

最小复现（pkg/proof/qcp-regression/implicit_wide_cast.c）：

```c
long long implicit_wide_cast(unsigned long long x)
/*@ Require 1 <= x && x <= 2147483649 && emp
    Ensure __return == x@pre && emp */
{ return x; }
```

将return改为`return (long long) x;`同样失败。输入区间内的转换精确且可表示；2^64并未写在C源码中。这里的区间只是独立回归fixture的测试合同，不是kernel的新条件。

完整命令由包门禁保存；单独复现示例（在work目录）：

```sh
/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info --input-file=pkg/proof/qcp-regression/implicit_wide_cast.c --coq-output-dir=runs/<新的目录>/implicit --coq-logic-path=WideProbe
```

实际错误：`Constant size is too large`，常量 `0x010000000000000000`（2^64），rc=1，未生成完整goal。它发生在隐式返回转换；显式cast fixture也在转换位置失败。

五个fixture结果：signed_identity、signed_subtract、unsigned_subtract均rc=0并完成符号执行；explicit_wide_cast、implicit_wide_cast均rc=1且报相同常量错误。前三项只作为前端/符号执行对照，不授予其全部VC证明信用。初始wide.c还用size_t/ptrdiff_t typedef和局部剩余计数，复现同样错误，见runs/phase-h-dev-01/。因此不是NEON/RVV、循环、合同库或巨大分配问题。

A_fixed的`ptrdiff_t k = pooling_elements`需要隐式转换；Bopt_fixed的`ptrdiff_t k = (ptrdiff_t) pooling_elements - 1`需要显式转换。规则工具v1.16未提供可审核的替代规则。当前只做了规范化预检，尚未建立两侧完整X-C/QCP证明单元。

建议：由QCP维护者修复64位unsigned-to-signed转换中2^64的内部数学常量构造，或者由监督者批准并发布有等价依据的规则支持。不能手工改kernel、加入INT_MAX条件或改变计数类型规避此错误。工具修好后先重跑这五个fixture，再继续C规格、不变式、共享库桥、VC/B1/闭包/见证。

原版不等价及全部补丁仍保留；本轮内存可读范围只作代码分析，没有保护页或崩溃实验。

实际QCP入口：/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/bin/qcp
解析后的二进制：/srv/home/yuechunsun/tools/lean/.local/qcp/QCP-V2.1.4/linux-binary/symexec
SHA256：`0e74c446cebca8c804ff9b838f07c67f23e31a093630675bc720b25c986e1032`。
