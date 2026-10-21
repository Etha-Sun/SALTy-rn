本目录是独立 word-lane shim C 版本，尚未验证。原 neon.c/rvv.c/spec.h 将逐字复制保留，原版继续保存在 arithmetic-v3/original；float vector 内部 lane 改为原始 uint32。原公开 uint16 逐项相等目标、全部输入（含 NaN/±0/∞）、n+3 可读 padding 域、终止和RTE均保留。

contract-map.json 列出原 NEON 31、RVV 17 共48个实际intrinsic：13个float相关需新word实现，35个整数/搬运接口需真实body合同与loop检查。先接真实vector算术及load/reinterpret闭包，随后整数shuffle/store、原block lane连接和原loop；不会把scalar adapter证明冒称原vector循环已证。所有新private fixed-scale要求需在原kernel调用点实际检查，不能加公开前置。

完整独立程序case/unit.c已保留原kernel/spec/harness逐字，接入13float raw-word wrappers与35原整数实现。parser02实际exit0；inventory02仅Qed生成491 unique目标/47函数，364 Qed、127未证，不是SMT成功。真实vector float闭包入口：`python3 experiments/kernel-wave3/f16-round/word-lane-vector-v1/run_vector_float.py /tmp/FRESH host01`。固定Bytes/3500model、WP64、depth32、30s/1024MiB、行政600s，47函数全部body/RTE/loop/termination/callpre共491目标，需488正义务通过和原三负控未证。源/模型/goal multiset逐SHA冻结。35整数wrapper和原kernel loops尚未验证；负控所有solver无failed需额外审真实session/日志，raw汇总不能单独断言。

静态callgraph-review.json核对47节点/72内部调用边、491义务含35真实调用前提，被选wrapper非stdlib调用闭包均在scope。native-replay01实际GCC O2/no-fast-math/ffp-contractoff对照保留原unit：4组×n=1..96共384例，覆盖NaN双符号/payload/sNaN、±0、±∞、subnormal和全部tail，全部uint16输出流完全一致（SHA b1853adde9afaabba0a8db5ac0b56e632af36ffdfa4a945d4e5f4fd7ee80a44d）。这是有限native回放，非穷尽验证或ISA桥。
