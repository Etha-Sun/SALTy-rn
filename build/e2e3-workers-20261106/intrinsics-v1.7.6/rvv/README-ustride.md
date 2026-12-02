# RVV v1.6.2：size_t 字节步长接口

四个新增 provider 的 stride 参数均为 `size_t`（库中为 `unsigned long long`，QCP `UInt64`）：

| 原 signed64 provider（逐字保留） | size_t provider |
|---|---|
| `qcp_p_vlse32_v_u32m2` | `qcp_p_vlse32_v_u32m2_ustride` |
| `qcp_p_vlsseg2e32_v_u32m2x2` | `qcp_p_vlsseg2e32_v_u32m2x2_ustride` |
| `qcp_p_vlsseg3e32_v_u32m2x3` | `qcp_p_vlsseg3e32_v_u32m2x3_ustride` |
| `qcp_p_vlsseg4e32_v_u32m2x4` | `qcp_p_vlsseg4e32_v_u32m2x4_ustride` |

可直接调用新增 provider，使用其默认规格，例如：

```c
qcp_p_vlse32_v_u32m2_ustride(&v, in, input_stride, vl)
  /*@ where b=b, n=n, L=L */;
```

无需 `where(ustride)`。`b/n/L` 是已有的内存窗口参数。

若保留 lowering 产物中的原调用名，在 QCP 单元中按以下顺序拼接：

1. `rvv_contracts_vlen128.h`（或 256/512）：包含全部旧规格和新规格；
2. `rvv_ustride_aliases.h`：仅重绑定四个调用名；
3. 原有的 caller body。

对拼接单元运行 `cpp -P -CC assembled.c > qcp-unit.c`，再交 QCP。QCP 自身不能代替完整 C 预处理器处理这个别名头。别名必须放在规范声明之后，确保原 signed64 声明保留；调用体无需手改。门禁对三种 VLEN 的直接调用和这个预处理路径都检查实际 goal。仅在需要 size_t 接口的 QCP 单元选用别名头；原生编译继续使用原规则工具生成的 RVV wrapper。

## 明确的实现定义转换选择

这里采用 **GCC/Clang 的 RV64 LP64 补码转换**，将 size_t 的 unsigned64 位模式解释为 signed64 的 `ptrdiff_t` 字节步长。这是对实现定义行为的显式建模选择，不是 ISO C 对所有实现的保证：

```
u = bits mod 2^64
decode(bits) = u                 if u < 2^63
               u - 2^64         otherwise
```

具名定义为 `rv_decode_ustride`；`rv_ustrided_tuple` 把解码后的值交给原 `rv_strided_tuple`。例如 `2^63 -> -2^63`、`2^64-4 -> -4`、`2^64-1 -> -1`。Coq 已证明解码范围、低/高半区规则、signed64 编码往返、与原模型的对应及长度。

可读窗口前提按**解码后的有符号步长**计算；寄存器表示、每分量任意尾部、输入资源归还和 frame 约定沿用原库，没有限制 unsigned stride 到 INT32_MAX。环境仍须为所选择的 RV64 LP64 转换语义。

QCP-017 本身未修改；新接口避免在这些调用中构造 C 层 unsigned64→signed64 转换。若仍调用旧 `long long` provider 并传入 size_t，原前端限制仍适用。

## 证据和迁移

- `ustride_abi_check.py`：4 provider × 3 VLEN × 8 个 unsigned 边界 × 直接/别名两条路径，192 个符号调用；实际 goal 保留 UInt64 参数和显式解码模型，无 C 有符号转换。含 `>=2^63` 的情况仅做符号/编译分析。
- 原生小步长差分：unsigned 位模式的正步长、0、以及表示小负步长的高位模式，直接传真实 RVV intrinsic，由编译器执行转换，QEMU 与 Coq 逐比特核对；不执行大跨度访问或分配大窗口。
- 原生编译静态断言核对 RV64 Clang 的 LP64 类型和边界转换；这个工具链提供了本轮实测证据。GCC 同语义作为本接口所声明的部署约定。
- 本目录的合同/别名头和 Coq 模型无工作目录路径。完整库门禁从另一目录的副本运行，见 `REPORT-v162.md`。

## v1.6.3 跨步存储

新增 `qcp_p_vsse32_v_u32m2(uint32_t *base, long long bstride, const vuint32m2_t *v, size_t vl)` 和同签名但步长为 `size_t` 的 `qcp_p_vsse32_v_u32m2_ustride`。三种 VLEN 均支持。QCP 的 signed64 参数使用 `long long` 表示原生 LP64 `ptrdiff_t`，避免 QCP 把 plain `long` 当作 32 位。

```c
qcp_p_vsse32_v_u32m2(out, signed_byte_stride, &v, vl)
  /*@ where b=b, n=n, L=L, A=A */;
qcp_p_vsse32_v_u32m2_ustride(out, size_t_byte_stride, &v, vl)
  /*@ where b=b, n=n, L=L, A=A */;
```

`b/n/L` 表示已初始化的可写 UIntArray 窗口及其原内容，`A` 是完整源寄存器内容。后置条件归还未改变的寄存器，以及窗口的新内容 `T`，满足 `rv_vsse32_ok` / `rv_uvsse32_ok`。size_t 路径沿用上述 LP64 补码解码，别名头也覆盖该存储调用；拼接顺序及 `cpp -P -CC` 要求不变。signed 调用单元不要使用 unsigned 别名。

每个活动 lane `j` 写 `[base+bstride*j, base+bstride*j+4)` 的四个小端字节，未覆盖字节严格保持 `L`，窗口之外由分离逻辑 frame 保留，完全不读 inactive lane。要求首、末活动元素均位于窗口；窗口为连续区间，因此涵盖中间元素。`vl=0` 不写；负值、0、未对齐、交错步长均可建模，无 INT32 步长限制。

[RISC-V V 1.0 访存规范](https://docs.riscv.org/reference/isa/unpriv/v-st-ext)规定跨步元素访问无序。对于互不重叠写入（例如 stride=8），每个写入字节都唯一确定，间隔和前后原值全部保留；`rv_vsse32_unique_byte` / `rv_vsse32_frame_byte` 提供对应 Coq 规则。重叠时使用保守的逐字节关系：覆盖字节必须来自某个覆盖它的活动 lane，不能承诺递增 lane 的最终写入顺序，也不承诺跨字节相关性。这是允许结果的过近似，不限制输入域。需要唯一结果的调用可证明其写入互不重叠，无需增加库的前置条件。

## v1.6.6：具名稀疏存储规格 `sparse`

两个 `vsse32` provider 都新增 `sparse` 规格，原默认规格逐字保留。
新增规格放在可选扩展头 `rvv_sparse_contracts_vlen128.h`（或 256/512）中，
在原 `rvv_contracts_vlen*.h` 后拼接；size_t 别名头仍在这两个头之后。
旧单元只使用原头文件，其隐式调用完全保持原状。

QCP 的多规格选择有两项前端限制：后续无名声明会使较早的具名规格失效；
多规格函数传 ghost 参数时必须显式选择规格。扩展头依次声明 `sparse`、
与旧默认规格内容完全相同的 `window` 别名。选用扩展头的单元里，vsse32 调用
显式写 `where(sparse)` 或 `where(window)`。window 的声明去掉规格名后与旧规格
逐字相等，门禁检查此等式。这个扩展头不需要新的 provider 或源码改写。

```c
qcp_p_vsse32_v_u32m2(out, signed_byte_stride, &v, vl)
  /*@ where(sparse) A=A */;
qcp_p_vsse32_v_u32m2_ustride(out, size_t_byte_stride, &v, vl)
  /*@ where(sparse) A=A */;
```

前置资源为 `rv_sparse_undef((size_t)out, stride, vl)` 和完整源寄存器
`UIntArray::full(v->s, VLEN/16, A)`。unsigned 版本中的 stride 为
`rv_decode_ustride(size_t_byte_stride)`。后置资源为
`rv_sparse_full((size_t)out, stride, vl, rv_vse_u32_list(vl,A))`，归还原寄存器。
头文件已导入 `VektoRvv.RvvArray`，编译其 Coq 文件时使用同一 `-Q` 映射。

两个谓词只枚举活动位置 `out+stride*j`（`0<=j<vl`）的 UInt cell，递归顺序为
lane 顺序；这只是分离资源的排列，不指定硬件写入顺序。`undef` 是 `UInt |->_`，
允许旧值已初始化或未初始化；`full` 是 `UInt |-> A[j]`。除此之外不持有任何窗口，
因而间隔、不活动位置以及外部资源全在 frame 中；调用后初始化状态和值严格保持。
这里没有新增预初始化或清零要求。调用者证明 `rv_sparse_disjoint(vl,stride)`：
不同活动 lane 的四字节区间不重叠。stride=8 可直接用
`rv_sparse_disjoint_stride8`；`abs(stride)>=4` 的一般情况也有已证引理。
可写地址范围由活动 UInt 资源给出，不要求间隔可读或已初始化。

`vl=0` 时两个谓词均为 `emp`，不写任何位置。`rv_sparse_undef_cons` 和
`rv_sparse_full_cons` 可展开一格；`rv_sparse_full_to_undef` 允许覆盖已初始化的
活动位置。`rv_sparse_full_nat_prefix` 证明该资源不依赖 inactive lane；
`rv_sparse_two_with_gap` 展示 stride=8 两格资源可与任意 frame 共存。
普通 UInt 的 full→undef 转换也可逐格使用。全部这些是 Coq 定义和已编译引理，
不是额外公理或 intrinsic provider。

保留原名的 size_t 别名路径与上节一致；别名只改 provider 名，不改
`where(sparse)`。使用 signed64 调用时不要 include unsigned 别名头。

`lib/check.py --jobs 32 --run-dir <空目录>` 新增 `sparse_check.py` 子门禁。
它从源码生成三种 VLEN 的 signed/direct/alias 调用，证明全部 QCP witness，
含任意 `F : Assertion` 的 frame 以及一般 vl、0、1、VLMAX；检查 Print Assumptions。
差分直接执行真实 RVV intrinsic，扫描所有 vl，含 stride=8/-8/4/12、未初始化活动位置、
全未初始化间隔、混合间隔、非零已知初值以及成对 inactive lane。未初始化且未写的
位置不在 C 中读取；Coq 用 `None` 表示其保留状态，已知间隔由硬件直接输出并逐比特比较。
差分是忠实性证据，初始化状态的普遍 frame 保证来自分离逻辑模型。
