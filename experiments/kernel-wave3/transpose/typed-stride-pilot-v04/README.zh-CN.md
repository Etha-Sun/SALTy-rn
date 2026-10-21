这是独立C/shim修改版的proof调度候选，仍非原kernel已证。

v03完整5callee运行在300.094秒预算终止，最终raw0/0、36非structural均缺结果，输入不变且无执行错误。这是行政停止，不能说36成功或36失败。官方ProverScript源码确认全局solver先于每个策略节点，global tip,cvc5,z3使每次clear/unfold之前重新尝试30秒SMT。证据见scheduling-review.json。

v04仅改harness证明策略与runner调度：全局tip，所有非平凡叶显式CVC5/Z3各30秒；4个普通callee有显式leaf绑定，store唯一StoreDispatch按Value/Padding/RTE/Footprint精确guard先尝试，最后leaf处理其他义务。通用绑定放在最前，actual hints逐46条已审，subrange保持TransposeSepBoth优先。首次准备的相反hint优先序记录保留setup-first-hint-order，未启动SMT且未计proof。

strict prepare2632tokens，7源fresh --fuzz0/canonical逐字审计通过。实际普通C/spec/shim/contracts/model与v03相同，无新cut/helper/precondition。fresh none145/46，与v03全部goal IDs相同。

先controls controls01（仍allsolvers），合格后bodies callee01，300秒/WP32/30秒1024MiB/depth64完整36raw。全闭后同snapshot bodies root02独立fresh。原来32条及各条局部成功均不继承/相加。main99表项、11caller及其51前驱、NEON与原uintptr/char路径仍待证。

最终证据：controls01合格3/4；完整5callee两轮36/36（15.892秒、15.530秒），精确集合/10005输入锁/必要策略叶均审计，持久evidence/body-callee01-root02。完整main01实际83/99、254.413秒、8/11caller、10012锁相符；16pending=10timeout+6unknown，未闭合main。main包含terminates/exits两个实际Valid raw，早期runner写死97的预测不正确，原runner/raw保留，main-review.json更正实际分母99。
