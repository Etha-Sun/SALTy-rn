# 监督者（11-12）：用户已签字
用户原话："没问题没问题，同意同意"。批准对象（精确哈希）：c03 `manual-rewrites/msg02t/03-gemm-neon-k-selfassign.patch`（76a16984280f9690385d74e073e50a7d6cafac07d9a147417d33173b5570ac43）、c03 `manual-rewrites/msg02x/04-igemm-neon-k-selfassign.patch`（6256fc228ad43bf4fa0830ffa211e18548ed9c5622d83fd41c21c8efe8dcecf4）、c11 `manual-rewrites/01-neon-bh-selfassign.patch`（db032f9ae52b258955176025be7f062c31f2472ef6b094b746482ff790c5eca2）。
可以把补丁纳入正式包：门禁从钉住的工具输出 fuzz=0 重放并核对哈希，ledger 登记为"用户签字的 QCP 前端绕行"（签字时间 2026-11-12），去掉 manual_patch_unsigned 标记。其它要求不变，继续做到完整门禁 rc=0。
