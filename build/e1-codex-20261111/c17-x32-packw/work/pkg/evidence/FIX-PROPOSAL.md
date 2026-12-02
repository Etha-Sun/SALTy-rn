# c17 packw 最小向量修复提案（待监督者批准）

日期：2026-11-12。标记：`[VEKTO-V-候选]`。本轮只提交方案，没有生成、应用或证明新修复补丁。

依据 `HANDOFF-c17.md`、完整 `E1-COMMON.zh-CN.md`（含最后三节）以及 `research/project-plan-20261102/FIX-AUDIT-20261112.zh-CN.md`：旧 `pkg/variants/Bopt_fixed-padding.patch` 的标量尾循环修法作废。旧包、REPORT 和 L1 文档中对该变体的许可与测试描述仅是历史记录，不能作为本提案获批或完成证明的依据；本轮保留历史文件，不继续运行旧修复版证明。整核等价性仍未完成。

## 1. 冻结基线及参考语义

改动对象仅为 `impl/x32-packw-gemm-goi.Bopt-rvv.c`，来自最终优化 RVV 提交 `80feb4564cb470de301062109b6f89db672bdf9d`；SHA256：
`4e84101eb1e3c8e92d5f0f935dc4bff6ced5bf9d620e1aeced88acf69745a8f9`。

XNNPACK 参考固定为本地 `benchmark/XNNPACK` 的提交 `867d5a344790802ee067be62f572c2e2722bf6fb`，以下文件:行均相对此目录。本轮直接核对了参考 packer 和消费者源码。

参考 packer：`src/x32-packw/gen/x32-packw-x2-gemm-goi-neon-ld2lane-u2-prfm.c`，SHA256 为 `2bc19fe7a813aabd1feef3e6eabf3cc724db5eb73e897a5d95074c522cda7a3c`。

- 第 91–99 行：奇数尾通道，有 bias 时只写第一个 bias 槽（94）；NULL 时用两字向量清零两个槽（96–97），随后指针跨两字（99）。
- 第 100–104 行：每次只写实际通道的一个权重（102），输出前进两字（103）；第二权重槽保留调用前内容。
- 第 105、107 行：额外字节跳过和组间输入推进。

调用/观察依据沿用 `pkg/evidence/L1.md`，其中旧变体部分不适用于本提案。`src/configs/gemm-config.c:1612–1618,1632–1638` 配对该 packer 与 NR2 GEMM；`src/f32-gemm/gen/f32-gemm-4x2-minmax-neon-lane-ld64.c:64,76,94` 分别读取两字 bias、交错权重及两字权重余数。因此依照 BRIEF 指定的完整 packed-buffer 观察判定，填充槽差异是本实验要修的真实偏差。不能由“被读取”进一步声称最终有效 GEMM 输出数值不同，消费者只保存有效输出 lane 的边界继续保留。

L1 的合法调用与非零初值依据：`src/operators/fully-connected-nc.c:130–144,218,325–333,1233–1244,1484–1505`、`src/microkernel-utils.c:157–170`、`src/operator-utils.c:24–42`、`src/xnnpack/allocator.h:54–57`。没有增加偶数 nc、预清零输出或忽略填充的前提。

## 2. 推荐方案：仅奇数尾通道使用跨步向量 store

保留完整通道对的 tuple 构造和 `vsseg2e32` 段存储结构，保留所有原有向量加载、VL 选择、向量循环、循环步长与 NC4/NC2 调度。只有单通道尾部的写入改成步长 8 字节的向量 store，避免写入第二通道槽。这采用 HANDOFF 明确允许的“只写实际通道的跨步存储”。

同一改动在有/无 bias 两条路径出现，抽取一个共同的 `static inline`，拟放在 include 之后、主函数之前。拟新增的完整 C 代码为四行：

```c
static inline void packw_store_single(uint32_t* p, vuint32m2_t v, size_t vl)
{
  __riscv_vsse32_v_u32m2(p, 2 * sizeof(uint32_t), v, vl);
}
```

此 helper 本身没有逐 lane 循环；差分测试必须执行其原函数体。`static inline` 是否实际内联须在批准后检查编译结果，不能仅据关键字宣称没有调用开销。

| 冻结 Bopt 位置 | 拟修改 | XNNPACK 依据及必要性 | C 行数（新增/删除） |
| --- | --- | --- | --- |
| include 后新增 helper | 上述四行，仅提供 stride=8 的向量 store | packer:102–103，写实际通道、跨过填充；两条 bias 路径共用实现 | +4/−0 |
| 144–147 | 四行 tuple 构造及段 store 替换为 `packw_store_single(p0w, vw0, vl);` | packer:100–104；原段 store 额外把每个第二槽写零，偏离保留原值语义 | +1/−4 |
| 245–248 | 同样替换为同一 helper 调用 | 同上；NULL bias 不改变权重槽的参考语义 | +1/−4 |
| 236 | `__riscv_vse32_v_u32m1(p0, vzero_m1, 1);` 的最后参数改为 `vl2` | packer:95–99；NULL bias 必须清零两字，原 Bopt 只清零一字 | +1/−1 |

合计 **2 个逻辑改动点、3 个主函数修改位置、1 个共用 helper；C 行数 +7/−9**（包括 helper 全部四行；不计空行或补丁上下文）。两个尾路径属同一个权重槽修复，NULL bias header 是第二个逻辑修复。此处代码只是精确提案，尚未落成变体文件或补丁。

不删除暂时闲置的 `vl_max2/vzero_m2` 初始化，不增加清理改动。已有完整通道段存储仍使用原实现；奇数尾部继续每轮处理 `vl` 个权重。不要把段 mask 当作字段 mask：两字段 segment store 的段掩码不能只禁用每段第二个字段，因此不采用这种看似只改一条 store 的办法。

## 3. 语义与范围说明

设一次尾部迭代前 `p=p0w`、`w=w0`，选得 `vl`。保留的向量 load 读 `w[j]`（`0 <= j < vl`），新 store 写 `p[2*j]=w[j]`；`p[2*j+1]` 不写，故保留初值。`w0 += vl`、`p0w += 2*vl`、`k -= vl` 原句不变；循环结束仍读完 kc 个权重并跨过 2*kc 字的布局。无需读取填充再写回，也不新增对填充内容的输入假设。

NULL header 使用原 `vzero_m1` 和 `vl2`。指定 VLEN=128/256/512 时 e32m1 均能取 VL=2，故该 store 写两个零，与参考一致；有 bias 时仍只写一个槽。`extra_bytes`、组间推进、只读输入别名和 `[VEKTO-C-018]` 输入/输出分离保持原约定。这里是供审批的逐处语义说明，不是源级精化证明。

原版不等价反例继续作为主结果：g=nc=kc=1，nr=2，kr=sr=1，extra_bytes=0，输出初值 0xdeadbeef，weight=0x40000000。带 bias=0x3f800000 时，原 Bopt 把第四字改零；NULL 时另遗漏第二字清零。原版 QEMU 证据见既有 REPORT；未对本方案声称新的执行结果。

## 4. 性能影响与备选方案

完整 NC4/NC2 优化循环不变。奇数尾部仍是一次连续向量 load 加一次向量 store/迭代，循环次数和 VL 与原版相同；每轮写入从 `2*vl` 字减至 `vl` 字，去掉该路径的 tuple 拼装。NULL header 仍一次向量 store，仅增加一个有效 lane。

**性能未测，不能声称无退化。** 跨步 store 在目标硬件上的吞吐可能低于双字段段 store，编译器也可能改变 vtype/寄存器安排；指令数或写流量减少不足以推出加速。批准后应检查 RVV 汇编仍为向量 load/store、helper 内联，并在同平台比较奇数 nc（尤其 nc=1、不同 kc）以及偶数 nc 的性能。QEMU 仅用于语义回归，不作为硬件性能证据。

另一方案是先跨步加载第二槽原值，替代原 tuple 的零字段，再保留两字段段 store。它能保留奇数路径的段 store 指令，但每轮新增一条跨步 load，并读写本应保留的填充，访存负担更大，也需要新的库/工具支持；不作为推荐。旧标量循环方案不再考虑。

## 5. 审批后依赖和验证安排

本轮检索当前统一库 `intrinsics-v1.6.1/rvv/` 及 `tools/rvv_ptr_lower/`，未找到 `__riscv_vsse32_v_u32m2` 支持。不得因这项缺项改回标量、手写 intrinsic 合同或手改 lowering 结果。监督者批准方案后，需先提供并钉住支持该 store 的统一合同和规则工具版本；若届时最新版仍缺项，按共同规则登记 `REQUEST-INTRINSIC.md`/工具请求，由维护者补齐。

请求语义应覆盖三个 VLEN，明确 stride 以字节计；VL 内每个 j 写 base+8*j，保留中间槽及外部 frame，且不依赖向量尾部的未定义值。helper 是有函数体的普通 C 函数，需要独立证明或经获准工具展开，不能仅声明合同后跳过函数体。

获批并补齐依赖后，才生成对冻结 Bopt 的新补丁（fuzz=0），重新钉哈希与生成 lowering，替换失效变体的证明输入。先做非零填充、NULL/非 NULL bias、kc 在 VLMAX 两侧、奇偶 nc、组及 extra_bytes 的完整状态回归，再证明 A 与新变体的源级义务。新运行使用 `--jobs 32` 和有限进程时间/内存预算，保存独立日志；旧变体的测试或证明不授予新变体信用。

**当前决定：提案写完即停，等待监督者批准；不启动新修复版证明。** 这来自 HANDOFF 明确的“写完就停，等监督者批准后再证明”，以及 E1-COMMON 最高优先级的修复预审批规则。原版 A 证明与独立 QCP 定位可在之后按交接继续，不依赖本方案获批。


## MSG-08b 修订（监督者已批准，2026-11-12）

以 FIX-APPROVAL.md 末尾修订为准：取消 packw_store_single helper；冻结 Bopt 第144–147、245–248行各直接替换为 `__riscv_vsse32_v_u32m2(p0w, 2 * sizeof(uint32_t), vw0, vl);`，第236行NULL header仍改用vl2。2个逻辑改动点，C +3/−9。XNNPACK依据、写槽语义及性能限制与上述推荐方案相同。此处重复两条单行调用是监督者为避免VECPARAM/VECCALL规则明确批准的修订，不额外引入清理。

补丁已零fuzz、无offset重放；v1.19工具已接受（58 rewrites、0 rejections），因此旧helper工具请求已解除。新统一库vsse32合同仍待发布。当前变体与generated body均通过QEMU完整状态差分，硬件性能仍未测。
