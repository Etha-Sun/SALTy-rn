# 第三轮 kernel 补证

基线为 `origin/feat/shim-c@1b5c4625`。本轮工作树位于 `build/shim-c-next`，
分支为 `feat/shim-c`；旧本地同名分支完整保留为
`archive/shim-c-pre-wave3-101fc27d`。原 `build/shim-c` 工作树未覆盖。

用户授权高并行补证、查阅网上证明方法，并直接在 shim-c 提交进度；
随后明确要求按阶段集中提交，避免每个 kernel 数十个 commit。
本目录采用独立候选、独立日志，原普通 C、公共 spec 和历史结果保留。

简明进度日志见 [PROGRESS.log](PROGRESS.log)。新增整核通过才用横线框；
局部结果和失败定位使用普通文字。正式清单仍为16项，本轮新增0项。

## 证据入口

- `environment/smoke01-summary.json`：当前安装环境新跑 f32-vadd 571/571，
  目标 ID 与旧报告一致，source/model 前后 hash 不变，正反控制合格。
- `conversion/`：误从较旧 seed 重证 qu8/qs8-f32-vcvt，保留诊断与纠错记录。
  这两项在基线已经收录(994/994、957/957)，绝不计作新增 kernel。
  独立恢复 Typed+plus，原 Cint/libc 原样迁移，较小替代 proof 仅作研究。
- `audit/qu8-official/`、`audit/qu8-v3-official/`：原 checker 的旧 seed
  独立重放；不是待证 kernel 的新增准入。多余 canonical 已行政停止。
- `sqrt/`：恢复独立 native32-direct 模型，明确区别于缺文件的原 v6；
  保留 sqrt 的完整 IEEE 中间后件，补 codec、点式 helper 与 caller。
- `f16-round/round-exact-instance/`：同新模型原 round helper 5/7、候选9/9，
  新增两条 cut 实际闭合；全部14个 global 和正反控制已检查。
- `audit/round-independent/`：主审从普通 C 和 patch 重新应用并独立复验，
  helper9/9、global14/14，目标 ID一致、source/model前后hash不变。
- `f16-round/f16-model-witness/`：旧 fabsf 合同允许负零的抽象 witness，
  不是实际 kernel 反例；外部合同修复须独立模型版本并保留 TCB 边界。
- `vcmul/`：入口12条新诊断9/12，没有新增净关闭，精确失败公式保留。

正在运行的记录以完整 raw、退出码和哈希为准。scheduled、实时 Valid、
局部通过或无最终 raw 的行政超时均不当作整核成功。本轮正式准入数量
在完整验收、独立重放和打包 canonical 完成之前保持原来的16项。

## 网上方法与实际采用

[Frama-C 33 WP 手册](https://www.frama-c.com/download/frama-c-wp-manual.pdf)
支持打印 VC、显式实例化和可复验的策略。round 的改动只精确选择已有
same_value 量词并实例化两个 lane；没有新前提。conversion 用同类方法
处理 prefix、tail 和 C 下标的无溢出等式。

[WP 官方说明](https://www.frama-c.com/fc-plugins/wp.html)说明 Qed 在外部
求解前化简公式。实测增加 `-wp-par` 无法并行化一个进程中大量 Qed 工作；
独立目标/候选重放可以并行，但最终仍需完整覆盖审计。

[Why3 工具文档](https://why3.org/doc/manpages.html)提供导出、变换和候选
反例检查。这里优先保存真实 sequent 和标准策略反馈，不把 SMT model
直接当作 C 反例；新 prover/driver 不能偷偷替代原固定模型。

Gappa、Flocq 的 sqrt 分解方法及其接入限制详见 `sqrt/README.zh-CN.md`。
本轮没有把 Real 近似替代原生 IEEE，也没有因证明困难添加 inverse/地址公理。
