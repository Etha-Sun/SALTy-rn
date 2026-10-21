proof-only共享地址策略迁移：从round v14完整48/48 store +16/16 globals出发，仅把sqrt已checked VmemIncluded策略应用于equivalent和caller requires。先选主函数43个实际mem_access义务，旧v10为24/43；不扩大公开域，不新增helper、axiom或假设。最大行政600s、每SMT30s/1GiB、WP64；本结果不能替代79函数完整准入。

rte01的rte_mem_access过滤未匹配任何属性：0项，不计通过。实际RTE emitter标签为mem_access；run_mem.py使用此标签并强制检查原43个exact goal ID，不接受空scope。
