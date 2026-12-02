> MSG-02h更新：下文Bopt_fixed指前轮NaN-only历史版本；现已按授权修正其ptrdiff_t计数，旧的大计数修复配对差异不再作为当前版本结论。当前宽计数模型支持见pkg/spec/CountRepair.v，原版不等价证据仍保留。新阻塞见REQUEST-QCP.md。

# MSG-02g：计数问题的 L1 证据

分类遵循监督者裁定：冻结 A 的 int 截断为 **SRC-候选**，归于 Keagan 的 NEON 原件，不归为固定 XNNPACK 版本的bug。`A_fixed` 标 `[VEKTO-V-候选]`，只将一行改为 `ptrdiff_t k = pooling_elements;`，其余字节不变。

## 原版及修复配对的两个结论

取 P=1、K=2147483649、C=4，每个通道的前K−1项为1.0（3f800000），最后一项为2.0（40000000）。旧output初始化为0，旧index为deadbeef。两侧使用独立有效输出缓冲区，满足C-018；C=4不需要尾部额外输出读取。

在当前LP64目标上，int为32位，ptrdiff_t为64位。K转int为−2147483647，B再减1为−2147483648；该次减法在int范围内，避免K=2^31的溢出问题。

| 函数 | 计数路径 | 值位/index |
|---|---|---|
| 原版 A | int k为负，跳过全部池扫描，保留旧输出 | 00000000/deadbeef |
| 原版 Bopt | 首行初始化，int剩余计数为负，写首行 | 3f800000/00000000 |
| A_fixed | ptrdiff_t k为正，扫描全部K项，末项获胜 | 40000000/80000000 |
| Bopt_fixed（仅NaN/零修复） | int计数未改，路径与原版B相同 | 3f800000/00000000 |

这里是源码控制流与L1模型结论，**本轮未执行上述巨大K的C/QEMU kernel**。原版的NaN/符号零反例另有门禁中的实际C/QEMU重放。本轮也没有声称QEMU内存不足；停止原因是修复配对仍需B计数裁定。

## 真实 init 可产生此值序列

固定XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`：pool_height=1、pool_width=K，input_height=1、input_width=2，padding_left=K−2=2147483647，其余padding=0，flags=0，channels=4，input/output pixel stride=4，batch=1。

- create (`src/operators/argmax-pooling-nhwc.c:35–95`) 的uint32参数可表示，池乘积非零，显式padding允许；无INT_MAX上界。
- reshape (`:223–250`) 得 padded_width=2+(K−2)=K，output_width=1；指针表17179869192字节，64位尺寸不溢出。
- init (`src/indirection.c:413–422`) 中x映射为 `min(max(pooling_x−(K−2),0),1)`，因此前K−1项指向输入pixel0（全1.0），最后一项指向pixel1（全2.0）。只需两个实际输入pixel加完整指针表，无需K个独立输入pixel。
- setup和operator-run不限制池大小到INT_MAX，行顺序没有被重排。分配失败时返回OOM，不是所有成功调用都K<=INT_MAX的证明。

## 已检查的 Coq 范围

`pkg/spec/CountWitness.v` 在 `runs/phase-g-package-03/coq/` 从源码重编译通过，复用旧包的 `ap_step`、`ap_scan_app`、`ap_scan_uniform`。它证明：

1. 32/64位计数及B剩余数、地址尺寸算术、K mod 9=3；
2. 上述init的早期/最后指针映射；
3. 原A跳过扫描、B/Bopt_fixed跳过余项的分支表达式，对任意被跳过body结果均成立；
4. 任意长度的1.0前缀后接末项2.0，完整扫描取2.0及末索引，九路末轮的1.0 fallback不会改变结果；
5. 所需长度的前缀确实存在，输入不靠空域获得结论；
6. 完整扫描观察与B的首项观察不同。

未展开或分配数十亿元素的列表。Print Assumptions仅出现STANDARD已有的四项经典/外延公理，无新增公理。这里没有统一intrinsic合同的私有替代，也没有C-to-model桥或VC_Correct证明，不能计为整个C函数的形式化反例证书。

新裁定只修复A，并明确Bopt_fixed保持NaN修复版，所以全域 `A_fixed ≡ Bopt_fixed` 仍不能成立。需要监督者授权另一个B计数修复变体或修订配对；不添加K<=INT_MAX条件。
