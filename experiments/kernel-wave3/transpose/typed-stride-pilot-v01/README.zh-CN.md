这是独立普通C/shim修改版 `x32-transposec-rvv-typed-stride-pilot`，不代表原kernel或原shim已证。原v03程序副本在original-v03/，原v03所有证据保持不动。本版不继承v03的9pointer结果。

相对v03只改 `__riscv_vsse32_v_u32m8` 的实际store语句：

`*(uint32_t*)((char*)p+i*stride)=a.lane[i];` → `p[i*(stride/4)]=a.lane[i];`

没有新增函数、前置条件或公理。原private合同已经要求 stride>0、stride%4==0、vl*stride<=PTRDIFF_MAX、vl<=32 和对应typed span有效；合同本身逐字不变。原公开spec/domain、NEON/RVV loops与intrinsics调用、模型share/driver/libc均不变。C整数乘法/偏移的数学说明见review/domain-map.json；这不是已检查的原新程序等价定理，且Typed原cast被抽象成任意w，不能宣称已桥接该抽象。

新v11 checker只为独立身份更新精确白名单及review哈希，sha/baseline/run逻辑AST同v10；仍禁止任意公共合同、assume/axiom，实际body/caller/RTE/frame/termination债务不省略。Proof SHA96df22815a16de15205bc0e19d4b54c1d6f98d17a5992a322d021f669e1bf36f；frozen SHAb1b5a8a067d95c35b20b16f2484d7dfd5317193eb33c0e5823ce581710138140。

actual strictprepare2632tokens，全7文件GNU patch --fuzz=0与canonical实际逐字审计通过。相对v03 canonical仅u32_shim.c变化。实际none-prover inventory145个Wpo表记录（含12 structural terminates/exits），5callee46表记录含10 structural；不是已证分母。模型9981 pins全匹配，其中原9975未动。

先跑新完整unit的正反controls，再跑新5个真实callee全部body：

python3 experiments/kernel-wave3/transpose/typed-stride-pilot-v01/check_five.py controls controls01
python3 experiments/kernel-wave3/transpose/typed-stride-pilot-v01/check_five.py bodies callee01

第二条必须在第一条accepted后。五body总300秒/WP32/单SMT30秒1024MiB。实际raw需覆盖所有非structural目标、所有5函数ensures，无错误/输入变更/遗漏/重复/未知goal才会selected_scope_closed；完整main、11caller pre、NEON和原实现仍独立待证。

新controls01实际合格3/4、32.599秒。新5body callee01仍32/36、64.924秒，同4目标timeout、errors空/unchanged，无missing/unexpected/duplicate，因此selected_scope_closed=false。4新exact packets显示旧不兼容cast/fresh w已消失，RTE显式为带nested uint64的typed偏移；尚需实际证明算术/heap关系，不能把消除模型cast警告当作proof关闭。没有启动caller/main。
