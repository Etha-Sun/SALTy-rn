原版 A 的源级证明组件。kernel.c 由统一 lowering 产物加注释组成；输入 Require 与 C tokens 未改。所有循环保留 c17_initial_params 的十个原参数绑定；support/C17Initial/InitialFacts.v 给出其定义和构造引理，没有新公理。

replay.py 从空目录重新编译数学依赖和18条策略、生成QCP goal、编译228项源级义务并实现 CheckedNeon : VC_Correct，最后检查假设白名单。所有输入均在pkg内，外部统一库/工具仍由ledger定位。Coq使用32 workers、每进程16GiB和600秒外层限额；不使用战术级timeout。

此组件不证明RVV或跨ISA等价，单独成功仍返回rc=3。主入口为 `python3 proof/check.py --jobs 32 --neon-only --run-dir <empty>`。
