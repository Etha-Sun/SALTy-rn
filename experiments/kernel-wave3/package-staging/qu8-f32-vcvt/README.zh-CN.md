# qu8-f32-vcvt v3 旧 seed 替代证明诊断

**qu8-f32-vcvt 已收录；本轮不是新 kernel，也不申请增加条目。** manifest 当前为 16 项，原 qu8 条目已有 canonical 994/994 的历史证据。本目录只保留从较早 seed 开始的替代证明诊断。此前“待准入”表述已撤回；不改 manifest、不替换已收录包，计数不从 16 增为 17。

普通 C、shim、public spec、integer.driver、interface 和 unit 从原 frozen 对应源逐字复制；单一 proof.patch 为 v3，SHA `28a24ec2b319db26c4b9aaa707ccb94c3853beac046ac50645d24d8be2b1c61b`。原 tools/checker/generator 路径保留；模型 lock 与排序 launcher 保留 `experiments/kernel-wave3/audit/qu8-v3-official/` 的被 pin 路径，不复制 launcher 后改层级。

build_package.py 和 staging frozen 作为此前包装尝试的原始记录保留，不再用于本轮准入或生成新包。脚本曾经仅创建新目录、对已存在路径拒绝覆盖；root 已创建的 v3 目录属于未收录的替代证明诊断，不能由目录名推断准入。

来源与窄范围证据见 `experiments/kernel-wave3/f16-round/qu8-v3-independent-review.json`。新旧包九项普通 C/spec/driver/interface 输入 hash 逐字相同；证明组织、历史 seed 和运行环境记录不同。v1 full 为 896/897，v2 malformed 是保留的包装失败，两路 v3 full 若完成也只作为替代证明诊断。已有 qu8 证据及其限制保持原样；本轮不生成 accepted 记录。
