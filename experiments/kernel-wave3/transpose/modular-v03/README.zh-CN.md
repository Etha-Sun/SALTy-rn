v03修复v02 proof.patch漏导出u32_shim.c证明注释的打包错误；普通C、公开spec、模型与v01相同。helper/cut/策略与v02相同，不宣称ghost pointer调用造成内存分类回退。v02全部raw、日志及打包失败说明保留；结果不继承。

packaging-audit.json独立fresh patch --fuzz=0后，所有7个C/H逐字等于完整intended annotated，再单独canonical恢复#line并逐字等于实际checker prepare。u32_shim.c的注释版与v01逐字相同；相对v02 canonical唯一C/H语义注释差异是补回该文件的原合同。2643预处理tokens、公开spec逐字不变。

none-prover实际stride_range公式恢复Prove:true，确认v02回退来自漏合同；此导出不是整核proof。需重跑controls、全部helpers body与19项core目标。全部新callpre/cut/原row仍逐项保留，无新增假设。

入口：python3 experiments/kernel-wave3/transpose/modular-v03/diagnose.py controls controls01；accepted后helpers helpers01和rvv-core core01。WP64、30秒/1024MiB、总900秒，complete/admitted固定false。v9同一精确审核合同，最终仍需两个真实kernel完整body、wrapper、callpre、frame、termination、RTE及helper/global闭包。
