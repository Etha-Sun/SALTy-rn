合并同快照：round v14共享store/globals + v15纯地址策略 + v16已checked实际有效区间helper（本体2/2、20caller pre/8旧harness RTE均闭）。另在RVV ghost lane实际调用相同helper，读取span使用原public允许的total+3 padding；所有新caller pre都保留在caller scope中。

普通C5609token、public spec及原函数合同保持不变；canonical body仍80。先helper实际2条，再caller所有new requires和原43mem_access，不从旧局部计数相加。

复制的scope.json中旧canonical_function_count=79及qualified_minimum说明尚未更新，实际canonical_body_functions列表已加入新helper为80；full.py按实际列表验证并选择80。v17运行中输入保持锁定，明确更正见scope-metadata-correction.json，不改运行中pin。

完整80函数 root-full01 已结束：1679/1754、75待证，990.467s。原43访存及新增39义务在完整运行中均通过。相对v10有43共同ID转绿、1个frame回退，未删目标；19条prover Failure保留，不能称完整环境无错。完整raw/命令/输入锁/121实际策略脚本及逐ID差异见evidence/root-full01。正式清单未改。
