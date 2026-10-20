本版普通C/spec/shim/model与v04相同，全部19项core义务保留；只改harness证明策略及搜索调度。清除二维forall数据不变式以加强待证命题，保留所需一维load/store/frame/索引事实，精确实例化pa_index及当前word关系。全部真实body和caller前提仍需证明，不将被清除的假设充作新已证事实。

core使用tip-only以免每个clear child先自动跑SMT；策略叶子显式CVC5/Z3各30秒/1024MiB。launcher给WP搜索depth32：原默认5不足以完成13次clear加instance。helpers、controls与最终body仍tip,cvc5,z3。模型理论没有改变；新增launcher自身hash纳入lock。

严格prepare2643tokens、7源逐字fresh replay/canonical审计、实际Frama-C parse通过；相对v04仅harness.c证明注释变，两个kernel C和原shim注释逐字不变。预览只有output_index通过1/1，原row0/1和point0/2仍保留；不将preview与本版计数合并。

入口：python3 experiments/kernel-wave3/transpose/modular-v05/diagnose.py controls controls01；accepted后helpers helpers01、rvv-core core01。均独立冻结输入并后验hash，selected complete/admitted固定false，未新增整核。
