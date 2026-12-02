# MSG-46 注解汇合候选

本目录是独立、未封存的 GEMM 注解候选。基线是已经批准的 MSG-45 入口身份与尾部余数注解；冻结 C、公开 With/Require/Ensure、intrinsic 合同与输入域不变。相对基线只增加 48 个 Assert，并加强原有 8 个展开体 Assert；没有修改 24 个 Inv 或任何 C token。原版 NaN 位不等价与条件 C-017b/C-018 保留。本目录不是完整内核等价性证明。

48 个新增切点是：8 个 vsetvl 后汇合、8 个标量 k 体入口、8 个 k 退出汇合、24 个展开阶段汇合（每个 MR、主/尾各三处）。展开阶段列出所有仍存活的向量数组，包括旧的 qcpv_t*、vb*、vacc*。History.v 用透明 Prop 定义保存每次官方 load/FMA 的精确结果、各次独立尾数组及其长度、标量载荷的值和 bits32 关系；copy 的源、目标保持同一载荷。没有新增 intrinsic 合同、公理或公开前提。

8 个原有 Assert 同步保留加强后的完整 Inv，包括十个入口身份关系，以及尾部 nc<=N0%16。原有 Assert 未同步时，原生小单元的后续前提会遗忘这些关系；该诊断不计入完整内核字段证明。

24 个历史定义已经与真实 float 指针类型下的新鲜 QCP 原生翻译做 Coq 定义相等性检查，并独立检查类型和 STANDARD 假设。evidence/ 保存原生输入、目标、投影、证明与审计。它们检查历史编码，不代替新增 Assert 的建立义务、循环保持义务或完整 VC_Correct。

## 准备与完整生成

从本 work 目录执行；每个 run-dir 必须不存在。

```sh
python3 pkg-gemm/proof/gemm-joins-msg46/prepare.py --vlen 128 --jobs 8 --prepare-only --run-dir runs/msg46-supervisor128-review01 --memory-gib 192 --seconds 86400
```

该命令严格重做已批准的、包内钉住的 R58 lowering（12 处），核对旧输出 SHA，从冻结输入重建 MSG-45 基线，再应用注解规则，核对新 unit SHA、全部 C token 与公开合同。只准备，不启动 QCP，成功返回 3。

监督者先运行 VLEN128：

```sh
python3 pkg-gemm/proof/gemm-joins-msg46/prepare.py --vlen 128 --jobs 8 --execute --supervisor-long --run-dir runs/msg46-supervisor128-full01 --memory-gib 192 --seconds 86400
```

完整生成是监督者命令，worker 没有执行。一次只运行一个 VLEN。生成成功仍返回 3；检查 generation/status.json 的 qcp_rc、实际 RLIMIT_AS、墙钟、峰值 RSS、完整 argv、unit/raw SHA 和原生字段清单。生成不是证明通过。256/512 只在128结果检查后另用新的目录运行。

resource_run.py 直接用 Python os.wait4 记录单个 QCP 的 rusage，以 monotonic 计墙钟，在子进程设置 RLIMIT_AS，并为进程组实施有限超时；不调用 /usr/bin/time。切片采用独立的 16/64 GiB、有限时长。完整生成的 192 GiB 是 MSG-46 交给监督者的例外，默认准备不会申请该内存。

environment-pins.json 单独记录新服务器工具哈希及与旧 ledger 的差异；历史 ledger 完全保留。没有下载安装 time，没有绕过 C/tool/source 身份校验。批准的 vendored R58 源及其输出、QCP/Coq、冻结库、源和 spec 均有 pin；该轮不迁移被冻结的 intrinsic 库。

## 证明侧

新完整 raw 尚未生成，当前新内核字段 credit 为0。新字段编号、分母、运输绑定与全部原生类型审计须重新建立。旧 cursor-192 的128/256各2825项只作 tactic 文本参考。Coq 编译新目标前，需在已有模型之后编译 History.v，并以本目录映射到 C03Msg46；以后重新分块/证明时保留这个模型依赖。旧代 importer/checker 不能直接把新 unit 当成 cursor-192 目标。

本轮测量、资源表、估算算法、失败和超时见 work/REPORT.md 的 MSG-46 节及 runs/msg46-*；完整门禁、公共调用链和新内核证明仍待后续工作。
