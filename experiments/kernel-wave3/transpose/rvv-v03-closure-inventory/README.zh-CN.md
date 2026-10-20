这是当前 rvv-address-pilot-v03 的同源依赖 inventory，没有创建新 candidate，未改源码、公开域、shim 或模型。

实际 C call closure 激活 ghost 函数后仅有6个 body：test_rvv、__riscv_vsetvl_e32m8、__riscv_vle32_v_u32m8、__riscv_vsse32_v_u32m8、proof_transpose_algebra、proof_transpose_subrange。唯一 native C 外部是 __assert_fail；Frama-C 实际使用 pinned libc 的 __FC_assert 合同，其两条 caller pre 显式列入 inventory。临时 ghost C 视图仅用于 clang call graph，绝不作为 WP 输入。

只读 OCaml hook 在原 Typed runtime 的 Wpo 表中列出145条记录：main99、load14、vsetvl5、store18、algebra5、subrange4。包含12个 structural terminates/exits，实际 report 的 raw 分母可能较小；这些数字不是已证数。None-prover 生成用时2.610秒、全部输入hash未变。首次插件编译括号错误保存在compile-failed01.json/inventory-failed01.ml.txt，没有启动WP；修正后的实际compile与command均保存。goal依赖只采集原生 VC_Annot.deps，空selected_goal_ids不代表前提已证，也不是完整传递闭包定理。

当前9pointer在同一冻结candidate上两次实际9/9，审计见相邻pointer-review.json。可复用这9条时，仍必须闭合所有其他循环不变量、cut、RTE、assigns、variant、postcondition及callee body/caller pre。原始uintptr实现和NEON不属于该pilot的通过结论。

下一最短scope是5个真实callee的完整body，先检查未修改strided store中的char*地址表达是否可证：

python3 experiments/kernel-wave3/transpose/rvv-v03-closure-inventory/check_scope.py callee-bodies callee01

总300秒、WP32、单SMT30秒/1024MiB。候选旧launcher固定WP64；新runner直接使用其逐字相同的pinned underlying Typed frontend，以调度参数落实WP32，理论、driver、libc、source均不变。实际raw逐项对照inventory；仅structural terminates/exits允许另列，其余遗漏、重复、意外goal、pending、执行错误、输入变更都会阻止selected_scope_closed。等实际body结果后再安排11条caller pre，不启动NEON或完整main。
