# f16 的独立 native32 + fabs 组合实验

本目录不是整核通过记录，也未加入 verified 清单。原有模型和结果未覆盖。

复用 `sqrt/model-native32-direct` 的已固定前端、原生 binary32 字节编码与
share；唯一 share 增量是定义 `native_abs_f32(x)=F32.abs(x)`，没有新增公理。
libc math.h 与 fabs driver 逐字采用 `f16-round/f16-fabs-model-v2`。
因此仍明确依赖 IEC fabsf 外部库合同，不是 libc 实现体证明。
NaN 只承诺类别，不承诺 payload/符号编码双射。F64 内存 codec 仍不支持。

新跑结果分别保存在 diagnostics 中：codec01 为34/35（仅故意 false 未证），
fabs01 为61/65（恰好四个负控制未证）。六个实际函数 six01 为95/95，4.572秒；
完整候选上下文 context01 为61/65，四负控制均 timeout，执行错误为空。
所有检查都核对实际模型文件和源输入前后 hash，没有继承旧模型通过数。
这些控制是拒绝测试，不是模型一致性定理。

候选由原 frozen 源与原单一 proof.patch 重建，14517个预处理 tokens 与公开
spec 字节不变。proof SHA 为443cb4aa9d24f1bbf4e8d7f7750817733d2b24b97d245384feaa61f904f9197e。
`candidate-source-guard.json`、candidate/frozen.json 和两个 model lock 固定来源。
provenance.json 保留创建时的 unqualified 状态，后续实际控制结果以上述记录为准。

下一步检查真实 reinterpret 函数与 caller。内部 L_bits32/L_f32of 目前没有
绑定到原生 codec，不能仅靠换模型就宣布这些合同成立；NaN 字节选择也需单列处理。
`run_reinterpret.py codec <新名字>` 检查五个实际 reinterpret body，尚不是完整程序验收。

运行入口：run.py 检查 codec/fabs 控制；run_case.py 检查 six/context；
每次必须使用新名字。固定 Bytes、新 Why3 配置，WP64、每goal30秒/1024MiB，
并保留退出码、完整 raw、错误扫描与输入审计。前端安装复用本机已恢复环境；
只有 Git clone 并不具备编译好的验证环境。
