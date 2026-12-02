# 需要监督者裁定：[VEKTO-C-候选] 输出 tile 布局

依MSG-continue第(1)项，本项需要明确公开输入域，未自行加入条件。无新公理、intrinsic缺项或兼容工具规则请求。

## 具体建议（尚未应用）

公开合同明确：当`nc > 16`时，`cn_stride % 4 == 0`；各输出tile的可写范围按真实stride计算。`nc <= 16`时不增加stride条件。C-018的输入/输出分离继续保留。

这比旧包无条件`cn_stride==64`更一般，也允许整float单元重叠；没有为SL证明方便新增`cn_stride>=64`。它是针对字节部分重叠问题的待裁定充分条件，不宣称已证明是最弱必要条件。实际operator使用64只是路径依据，不能默默替换公开直接调用域。

## 为什么 lane 观察不能直接推广到任意字节重叠

已编译的`pkg/proof/coq/StrideOverlapAnalysis.v`（`runs/continue-stride-analysis02`）用统一v1.2模型计算：第一tile的bias为`0x7fc12345`时，NEON lane结果为`0x7fc12345`，fixed RVV为`0x7fc00000`；两者都是NaN，满足批准观察。第二tile的lane结果均为`+0`。可取mr=1、nc=32、kc=2、zp=0、a与ksums/weights均0、scales与inv_scale均1、bounds为[-1,1]，两个panel分别填上述bias和0。

两份源码均先store第一16列，再store第二16列。如果允许`cn_stride=1`，第二tile的零字节会覆盖输出偏移1..64。偏移0的最终四字节只剩第一tile的低字节：NEON模型为`0x00000045`，RVV模型为`0x00000000`，不满足“数值相等或双方NaN”。该字节合成及关系否定也已coqc检查。

**证据边界：**这是源码store顺序加统一lane模型的代码分析，不是完整C函数体定理，也不是新C/QEMU反例。没有运行未对齐内存实验；符合共同要求的内存范围问题仅做代码分析。若公开C域本已排除这种布局，需要把相应对齐/输出tile分离要求写明及钉住依据。该分析不能冒称已经反驳任何尚未明确的合法调用域。

## 调用路径依据

已定位同一钉住XNNPACK快照的`src/operators/fully-connected-nc.c:2929`：GEMM context设`.cn_stride = nr << log2_output_element_size`。本16列f32微核对应nr=16、log2_output_element_size=2，即64。所读`fully-connected-nc.c`的SHA256为`7a73e1d97a1e2e120f18db397cf500b5c7ff657d1282f553e64870b14f8712d1`。此处是实际operator调用布局的依据；尚不把单一路径当成所有直接microkernel调用的公开限制。

需要裁定：是否批准上述stride为4字节倍数的条件，或给出原任务已经批准的输出域/观察定义。若要求支持任意字节重叠，应重新审查观察及修复范围；当前只改clamp、忽略NaN payload的lane证明不足以直接提供这样的内存级等价。

## 已完成且可复现

- `python3 pkg/proof/model_check.py --jobs 32 --run-dir <空目录>`：全部整数、乘法/FMA、clamp、流水线、recipe与调度的Coq依赖，STANDARD审计；此命令的0不是整核0。
- `python3 pkg/proof/helpers_vc.py --jobs 32 --run-dir <空目录>`：原math.h helper的15字段、原函数体O0/O2执行和STANDARD审计。
- `python3 pkg/proof/clamp_numeric_vc.py --jobs 32 --run-dir <空目录>`：实际lowered cleanup-clamp数值后置条件，三个VLEN各29字段及STANDARD审计。默认从空目录重新构建依赖；`--prepared-dir`只用于保留证据的局部诊断重试。

完整GEMM循环、packing/内存细化、caller及equivalent还未闭合，不能提交整核成功。
