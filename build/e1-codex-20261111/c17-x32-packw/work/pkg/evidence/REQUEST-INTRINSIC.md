# v1.6.6 已解决原稀疏存储规格缺项

MSG-20 指定的 v1.6.6 发布了可选 rvv_sparse_contracts_vlen{128,256,512}.h，提供 where(sparse) 的活动位置可写（可未初始化）规格。发布清单 SHA256 为27623ca91efdc62e9db33c2dad5bed71fd4fceab478b3bcbd881ed66da60dc09。当前包已采用该已发布合同，未修改 intrinsic 合同或追加输出初始化前提；Bopt_fixed 三个 VLEN 的整核265字段均已生成并逐项编译。完整新鲜重放结果见门禁 status.json。

以下是历史请求和失败记录，保留版本归属，不能解释为当前仍缺库规格。

---

# v1.6.5 当前阻塞（已校验发布并完成独立证明工作）

已按 MSG-15a-r53 接入工具v1.21及库v1.6.5，277文件清单校验通过，SHA256SUMS的SHA256为9d9039c51f3ea83aa56551667deec80f538182e137c2a58e3f25235a48bedf18。使用的9个库文件与v1.6.4逐字相同；三种VLEN的QCP输入在归一化策略路径后也逐字相同。v1.6.5新增floor不解决下述跨步存储规格缺项。

需要 provider 的已审阅具名稀疏存储规格（可保持函数名，仅用 where 选择规格），或已审阅的新 provider/别名路径。接受活动lane的可写、可未初始化 UInt 资源；未写位置及其初始化状态和值由frame保持。当前stride固定8、活动位置互不重叠，可由调用者证明；不得增加输出预初始化或清零前提。即使vl=1，首次写入的活动字也可未初始化；vl>=2时还必须保持间隔。具体问题及源码位置见下节。

独立项现已完成：A 228/228和18条策略、比较器三个VLEN各12项（含observer两项）已搬移重放；实际合同75声明/237变异；完整实际前提的构造性堆witness已编译并通过白名单；七个可用源码goal文件的B1文本扫描通过且有重复地址负控；调用清单与A/observer的已检查源码逐字绑定，仅修复版B缺函数体证明。原B 169/282字段每profile的配方也已归档，不声称原B满足错误的参考后置条件。

未自定义任何intrinsic合同。修复版整核VC生成仍受该共享规格缺项阻塞；full gate及relocated full gate保持未通过。

---

# v1.6.4 接入检查：跨步存储仍缺未初始化间隔的规格（MSG-08b 续做）

已收到并读取监督者 MSG-12a-v164.md，校验发布 SHA256SUMS = `80810173870db8d0b1d5d95e043eeb2b20af8c27ce44def58a650b30656ce55d`，269 个文件全部匹配。已钉住 v1.6.4，并启动批准修复版三种 VLEN 的整核 VC 生成。旧“函数名称不存在”阻塞已解除。

但该版本 `rvv_contracts_vlen128.h:1636`（其他 VLEN 同形）的 `qcp_p_vsse32_v_u32m2` 唯一规格要求整个连续窗口 `UIntArray::full(b,n,L)` 已初始化。c17 原规格 `pkg/spec/X32Packw/OutputMemory.v:16` 中 `PWOutput` 允许 `None`，对应 `UInt |->_`，实际输出无需预先初始化；奇数通道的未写间隔必须保持这种状态。stride=8、vl>=2 时，任何满足现有窗口上下界的连续窗口均含中间未写字，无法从此规格调用。`store_4byte_noninit` 也不能推出存在一个已初始化 UInt 值；不通过修改 Require 或清零输出绕过。

请共享库为该 provider 增加可靠的具名规格或新 provider，接受活动 UInt 位置的可写（可未初始化）资源，并 frame 保留所有未写位置，包括已初始化和未初始化的间隔。可以采用稀疏活动 lane 资源；如用 option-byte 窗口模型，必须明确间隔的初始化状态和值全部保持。仍须覆盖三个 VLEN 和 stride=8、vl=0 边界。此处只提出所需语义，不在包内定义任何 intrinsic 合同。若提供新名 provider，需配套已审核的别名/工具路径，不能手改函数体。

A 228/228 与比较器每 VLEN 12/12 已在只复制 pkg 的目录从源码重放；它们不替代 B 函数体证明。现有 B 的安全/纯逻辑及完整通道证明继续，不以库缺项停止独立工作。

---

# MSG-08b 当前请求：仅缺统一 vsse32 合同

修订已批准两处直接调用，不再使用helper。规则工具v1.19.0实测接受新源：58 rewrites、0 rejections，VECPARAM/VECCALL请求已解除。新产物见pkg/proof/lowered-fixed/和runs/msg08b-lowering-probe-01/。

仍需维护者发布v1.6.3的 `qcp_p_vsse32_v_u32m2` 合同与模型/证明（三个VLEN、stride=8、只写活动通道、中间槽和frame保留）。当前不补写本地intrinsic合同，不运行缺项的新修复版QCP。A和比较器使用现有库继续工作。

下面保留MSG-07a的请求经过，不能解释为仍需helper规则：

# MSG-07a：已批准向量修复所需统一合同（维护者已在处理）

请求：`__riscv_vsse32_v_u32m2(base, stride_bytes, value, vl)`，用于批准的 `packw_store_single`，调用位置在两个奇数 NC 尾循环。监督者已指派维护者补 v1.6.3，本文件记录依赖，不重复申请改变方案。

固定 VLEN=128/256/512；SEW=32、LMUL=2。实际 stride=8 字节，每个活动 j 写 base+8*j 为 value[j]，中间字及外部 frame 保留。需与库的完整输出资源模型相容，保留不活动 lane 的语义边界；不得以手写本地合同、缩小输入域或标量化绕过缺项。还需规则工具支持该 intrinsic，以及批准方案中的 static inline helper 参数 lowering/调用闭包。已批准方案/哈希见 FIX-PROPOSAL.md、FIX-APPROVAL.md 和 runs/msg07a-patch-replay-01/status.json。

当前不运行新修复版的 QCP；原生编译及 QEMU 不依赖该合同，已独立完成。发布时需收到明确版本及 SHA256 清单后再钉住依赖，不采用半写入的发布目录。

## 已实测的规则工具缺项

命令：`python3 tools/rvv_ptr_lower/rvv_ptr_lower.py <pkg/variants/x32-packw-gemm-goi.Bopt_fixed-rvv.c> --out-dir <empty-dir>`。本轮输出见 `runs/msg07a-lowering-probe-01/` 与同名 `.log`，版本 v1.19.0，退出码 1、rewrites=0。

两个拒绝项：`VECPARAM`（packw_store_single 的向量形参，变体第6行）、`VECCALL`（test_rvv 对该 helper 的向量实参调用，第149行）。这发生在 intrinsic lowering 之前，不能据此认为只补 vsse32 名称就足够。请工具维护者提供获准的用户 helper 向量参数 lowering/调用规则，或对该 static inline helper 的可靠内联规则；保持批准的 C 变体不变。不手工展开 helper、不新增本地 intrinsic 合同，不把旧标量变体用于当前目标。
