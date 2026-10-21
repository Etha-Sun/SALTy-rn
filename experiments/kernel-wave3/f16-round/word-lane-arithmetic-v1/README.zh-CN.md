固定原 scale 的集中算术小闭包候选。原版保留在 original/；case/neon.c、rvv.c、spec.h 与原版逐字相同，case/prototype.c 与已两轮179/181的v7逐字相同。固定模型/driver未修改。miniunit 是新 case/arithmetic.c 包含 prototype.c；原 kernel 循环未在本 scope 执行或证明，不能将结果说成原 kernel 完成。

本 scope 同时检查原始 word 载入、decode、已检查的显式赋值 encoder、整数 abs mask、固定0x1p+112f/0x1p-110f 的 dup→decode 乘法路径、直接 C 常数乘法路径、word add、两条完整算术链、bias和halfword位拼接、逐lane uint16 精确相等、byte-load→双uint16写入。NaN/-0/+inf/+0正控全部纳入；raw sign 始终从原始 word 提取，NaN符号正控预期0xfe00。

内部逻辑 ar_inf/ar_zero/ar_add 使用既有 ACSL \mul_float/\add_float，none-prover 实际公式确认它们对应 mul_f32/add_f32。新透明 datatype `arith_box=ArithBox(float)` 沿用已审的保守 constructor 路线，使 native 浮点逻辑等式可表达；proof_decode_native 有空 body 和 checked contract，须实际证明 sameFloat(x,decode(u))⇒native值相等。none公式是 `P_same(x,D(u)) ⇒ D(u)=x`，没有从native值反推原始 NaN payload/sign 或任意word inverse。该 helper 若未过，其全部 caller 绿色不计闭包。

该候选只处理原来的两个固定 scale，不引入 arbitrary scale 公理或公开输入限制。最终 scalar/point adapter 目标为精确 uint16 相等，后续仍须将各vector shim的body、lane映射、原n+3合法域和两个原kernel循环连接到这条参照，才能触及原 equivalent 公开目标。scalar adapter 路径的 NEON/RVV 命名表示其两种 scale 数据通路，不是已证明原 ISA 指令实现。

入口：`python3 experiments/kernel-wave3/f16-round/word-lane-arithmetic-v1/run.py /tmp/FRESH full01`。parser01 exit0、245目标/30函数；WP64、每 prover30s/1024MiB、行政600s。真实验收必须242正义务全部闭合，仅 wrong_false、wrong_nan_inverse、wrong_ar_raw_nan_sign 三条精确负控 ensures unknown/timeout，输入 hash 全同、实际exit0、执行错误为空。所有新helper body/callpre/RTE/termination在同一scope；callgraph-preflight.json 没有漏选内部callee，外部仅既有 memcpy。

实际 full01 为238/245（73.343s），source/model hash全部不变、stdout错误为空、exit0，但scope_accepted=false。四条正控 ensures timeout，另三条为预期负控；全部非control body与caller前置通过。point-closure-audit.json 审查逐lane uint16/point写入的完整依赖、共享具体 summary 定义和无环调用链，没有axiom/未证新前提；仍不删除正控绕整scope门控，也尚无独立fresh算术复验。

native-replay01/ 真正编译运行候选scalar和原original/unit.c（原NEON/RVV kernel，n=1且输入4个padding float）；GCC11.4，O0与O2均no-fast-math/ffp-contractoff。四期望值全部符合两边：FFC12345→FE00、80000000→8000、7F800000→7C00、00000000→0000。仅四点native检查，不是验证证明。失败SMT里的常量logical bitmask/shift归约仍需实际补证。

外部 memcpy 合同、固定native模型/工具链仍为TCB；本scope不调用fabsf。不继承v7计数，不改verified manifest，原kernel净关闭计0。
