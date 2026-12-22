# E1 f32-vmul：冻结原版与等价性检查(去掉无 NaN 条件)

A 为 SALTy-rn@be16280c7，Bopt 为 optimized-rvv-kernels@80feb4564，原版均在 impl/。生产源码没有修改；规则工具只用于生成验证单元。
原版逐位不等价：batch=4，A[0]=0x7fc01234，B[0]=0x3f800000，NEON 输出保留 0x7fc01234，RVV 输出 canonical NaN 0x7fc00000。此为 NaN 位差异，不是旧“数值相等或双方 NaN”观察的反例。

正式证明目标：只在 C-018（输入输出分离）与长度/指针/缓冲区布局/vsl_ok 条件下（**没有任何关于 NaN、有限值、符号的条件**，即输入可含任意 NaN、Inf、0*Inf 等），VLEN128/256/512 的整核 C 层部分正确性和比较器/组合调用返回 1。具体规格为 spec.c，定义为 proof/coq/Model.v、Observation.v：RVV 一侧的后置条件是精确列表 mul_values；NEON 一侧是 mul_related（逐 lane 与该列表 nan_eqv，即比特相同或同为 NaN）；观察关系 outputs_related 保持原包定义（数值相等或同为 NaN），compare_outputs 仍真实调用并证明返回 1。输入各提供 n+3 个已定义可读 float cell，输出各提供 n 个可写 cell；分离逻辑合同同时要求两个输入相互分离，沿用旧包的内存域，不声称支持输入互相重合、未定义 padding 或原地调用。非空性见证（Witness.v）含 NaN 输入。

浮点前提：binary32、RN/RNE、NEON FPCR=0、RVV frm=RNE、vstart=0、小端 LP64；不观察 fflags/FPSR，不证明终止性。±0、次正规数、Inf、溢出至 Inf、0*Inf 等生成 NaN 的 lane 全部在证明域内。

从空目录运行：

```sh
python3 proof/check.py --jobs 32 --run-dir /tmp/c21-fresh --repo-root /scratch/meridian/88/tools/lean
```

环境重新钉住（a13）见上级目录 ENV-NOTES.md：zig/QEMU 取自 armtools（只剩 QEMU 11.1.3，没有 7.2），XNNPACK 867d5a34 头文件子集在 deps/xnnpack-867d5a34。外部工具链默认从父目录查找，也可设置 VEKTO_REPO_ROOT 或传 --repo-root。库 v1.7.4 和规则工具均为包内冻结副本，ledger.json 钉住 manifest、校验和及文件哈希。新运行的 status.json 才是判定证据；历史报告、生成文件和申请缺项记录不能替代完整门禁。开发 --development --jobs 8，部分模式退出 3。

门禁重编译依赖与全部生成义务，通过 VC_Correct、Print Assumptions 白名单、B1、合同逐字比较和前后置条件变异检查。每次重跑原版/生成版与 intrinsic 模型 QEMU 差分，并检查模型负对照。QCP/Coq 每进程分别 64/32 GiB，墙钟有限，资源用 Python resource 记录。ISA 合同的通用可靠性、规则工具的通用语义保持及编译器正确性属于证明边界，有限差分不等于通用精化定理。
