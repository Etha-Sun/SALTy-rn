# qcpo_vld1_u8_mixed 请求：已由 v1.7.6 解决

先前缺项是短尾部加载所需的 mixed uchar 输入合同。监督者在 MSG-c30-03.md 发布 v1.7.6，新增 qcpo_vld1_u8_mixed 及官方 QCP-only alias、关系模型和可靠策略；原 vld1_u8 full 合同不变。

当前包钉住 v1.7.6 MANIFEST 和所用文件哈希，使用有效输入 batch 字节 full 加额外 7 字节 undef 的原定输入域。先前请求和停止记录保存在 history/msg02/。是否完成交付以完整门禁 status.json 为准。
