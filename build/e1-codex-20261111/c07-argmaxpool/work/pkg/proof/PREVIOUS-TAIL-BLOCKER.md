# A尾部旧输出读取：需要裁定的初始化合同覆盖

MSG-02j的size_t计数修复已完成，QCP-017不再阻止当前计数路径。这里是接入A实际载入合同时发现的另一问题，不是计数问题重试，也不是已执行的输出值反例。

## 对应原函数体

A_fixed保留A的尾部两行（约150–151行）：`vmax = vld1q_f32(ab); vidx = vld1q_u32(ib);`。当K>9且channels不是4的倍数时，第一轮只写active尾部的1–3项，第二轮仍载入四项。对应XNN_OOB_READS所需的可读地址范围可以由足够缓冲区满足；它不等于四项都已经写入有效值。

具体L1布局：K=10、C=1、P=4、池1×10、输入1×40、batch=1、输入/输出pixel stride=1、无padding、flags=0。输入和input额外空间都初始化，输出和索引各至少4项并有API要求的额外空间，但初始输出允许未初始化。第一个pixel第一轮写output[0]/index[0]，第二轮整载四项时，1–3项是尚未计算的未来输出。这里的四项都可放在逻辑输出tensor内部，不依赖不足的地址容量。

依据：固定XNNPACK的create/reshape只检查正尺寸/stride及池乘积，setup在src/operators/argmax-pooling-nhwc.c:328–350只保存output/index指针并建立输入indirection，未初始化输出。operator-run:987–1005直接调用ukernel。没有找到要求caller先初始化全部输出或future output的依据。不能自行添加初始化条件或channels%4=0条件。

## 统一库的确切要求

v1.2的qcpo_vld1q_f32要求存在完整的FloatArray::full(base,n,L)，idx+4<=n；qcpo_vld1q_u32同理要求UIntArray::full。所有NEON X-C生成的19种操作/拷贝名字都存在，问题是这里的初始化域，不能解释成函数名缺失。

最小静态QCP fixture在pkg/proof/qcp-regression/previous-tail/。两个full对照要求四项初始化，均完成符号执行；两个mixed fixture要求首项full、随后连续三项undef_full，均在上述载入的Require处失败。显式绑定base=p,n=4,idx=0，错误日志显示范围纯条件均满足，缺的是四项full资源。注意注释中的p+1是一个元素步长，即4字节，四项地址连续且容量充足。

QCP concrete memory modelMem.v把Noperm、Noninit、value分开；Assertion.v的mstore_noninit允许Noninit或已初始化value。pkg/spec/MemoryInitGap.v在实际Mem模型上证明拥有存储不推出存在初始化byte值，三个Print Assumptions均闭合。因此这不只是少一个数组merge策略，也不能把undef_full无条件加强成full。

这组fixture只作代码/合同分析，没有执行任何可读范围诊断的QEMU程序。它不证明当前A/B在active输出上数值不同，也不把未初始化inactive lane的处理直接定性为XNNPACK的新bug。

## 建议裁定

推荐把A的修复变体进一步限定为只读active旧输出/索引：用两个普通C helper各建4元素临时数组，先逐项写零，再复制前c项，最后调用现有vld1q_f32/u32。inactive值不写回，active值和索引保持原位；需要补充helper C证明及实际函数体差分，覆盖NaN位、符号零与尾部c=1/2/3。计数和B选择修复不变。这不需要新intrinsic，避免添加输入初始化条件。

不建议直接照搬当前XNNPACK的xnn_load_tail_safe_f32：它的局部padded[4]只复制active项，未把全部四项初始化，仍不能直接满足当前统一库的full4合同；上述建议明确先填零。

另一路是由库维护者审查并发布部分初始化载入/未定义inactive lane的语义及规则选择，明确它与C/ISA模型的边界。worker不能私改现有intrinsic合同或假设从undef得到任意full。

目前授权的具体改动是计数与B的四行选择；此前MSG-02g还要求A其他部分不动。请明确采用上述A尾部修复扩展，或采用经审核的库语义方案。未把任何尾部修复或初始化新条件放入当前包。
