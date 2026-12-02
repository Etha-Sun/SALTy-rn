> Resolved by MSG-11a-c11 (2026-11-12): adopt [VEKTO-C-031]/[VEKTO-C-024], the single-object input-window domain. The example below is outside that domain. No intrinsic-library change is requested. Historical analysis follows.

# v1.6.2 ustride provider 的地址回绕覆盖缺口（静态分析）

v1.6.2 的 size_t 接口与补码解码已采用；QCP-017 的 ABI 问题不再是当前请求。还需要官方库确认/补充 **64 位地址回绕时的 strided load 合同**。

取 W=1、H=2、IS=2^63、OS=8、PI=4096、PO=32。当前公开合同候选的全部数值范围、stride 条件、输入/输出范围不相交和缓冲区地址上界均满足。输入范围按原 NEON 的偶宽可读范围取 `4*((H-1)*(IS/4)+2*ceil(W/2))`。这里只分析公式；没有分配或运行大窗口。

RVV 剩余行数是 2，e32m2 的三种 VLEN 都可选择 vl=2。原生指令的第二行地址按 RV64 取模为 `4096+2^63`，在候选输入范围内。然而官方 `_ustride` provider Require 中的

```
b <= qcp_a0 + rv_stride_last(vl,rv_decode_ustride(IS))
```

变成 `b <= -9223372036854771712`，不可能由非负内存基址满足。`rv_ustrided_tuple` 的线性内存索引也沿用解码后的负 stride。因此仅把符号指针相加的 Coq 证明换一个写法，不能补上这个覆盖范围。

证据：`proof/coq/UstrideWindow.v` 的数值合同条件、provider 前提不可满足、实际地址取模等定理均已编译，三个 Print Assumptions 都是 Closed under the global context。重放入口：

```
python3 proof/check_ustride_window.py --jobs 32 --run-dir <空目录>
```

成功是局部分析 rc=3，不是整核门禁成功。第一次记录：`runs/ustride-window-v162-r1/status.json`。

请求官方库提供地址模 2^64 的窗口/列表索引合同（或指出当前已有可适用的 provider）。不自行改 intrinsic 合同，不把 IS 限制为 `<2^63`。如果监督者能给出 XNNPACK 实际调用路径中排除此例的代码依据，也可据此统一审查条件；目前未取得这样的依据。

这不是 A/B 的原生不等价反例，也不证明该巨大对象在部署中可分配；它证明的是当前候选域与官方合同覆盖范围不一致。NEON 其余义务继续处理。
