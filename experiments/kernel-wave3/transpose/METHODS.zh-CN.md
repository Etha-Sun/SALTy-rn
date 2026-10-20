针对 x32-transposec，只使用 Frama-C/WP 原生 tactics 组合，不加载自定义逻辑变换，不改变模型。

WP33 官方手册的 Domain Specific Tactics（27页）区分了 Array 与 Havoc：Array 拆分单点数组更新；Havoc 处理 assigns 导致的内存修改，按目标地址是否在修改范围内生成分支；Separated 可进一步展开对象基址/偏移关系。这正对应当前导出公式里的 memcpy(M,A,U,A,N)[P]，而不是 C 源中调用了 libc memcpy。所有 tactic 分支仍需实际关闭。

原生 Instance tactic 用 P1 等参数实例化已有全称事实；计划把向量 load/store 的 j 点分别实例化，再检查线性化偏移等式。这样可以区分索引代数、输入 frame 和向量局部对象 frame，而不是靠增加超时混在一条 row 目标内。

官方来源：https://www.frama-c.com/download/frama-c-wp-manual.pdf （§2.3.8、§2.3.10、§2.5）。本机实际 -wp-tactic Wp.havoc 和 Wp.instance 均已确认注册；更详细行为只读检查了安装目录 lib/frama-c-wp/core/TacHavoc.ml。复用的是标准 tactic，未修改工具源码。
