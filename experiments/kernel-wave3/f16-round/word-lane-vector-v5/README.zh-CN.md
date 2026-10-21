v4实际412/421，9正pending保留。本版isolated新shim C变体：仅vreinterpret_u32_u16 runtime body从8byte memcpy改为两个显式uint32小端打包表达式，其他34整数C函数逐token同v4，float C/kernel/spec逐字同。旧memcpy2post不称已证。

3u16store及2byte store loop assigns收紧为已写前缀；checkedsame/diffindex case、shift_uint16展开、included和退出i==vl重写策略从已验证floatstore pattern适配。Byte store原byteposts全保留，新增3个uint16结果post；两新ghost数学helper的真实body、call和6byte cuts/2shift no-wrap cuts全部在scope，未证helper不可借caller过关。

parser01exit0、Qed inventory446unique/37函数（274Qed、172待SMT），无新solverclaim。先 `python3 experiments/kernel-wave3/f16-round/word-lane-vector-v5/run_eight.py /tmp/FRESH eight01` 检查99目标/8关键函数（含两个新helperbody）。成功再run_integer.py同快照446/37全body，所有正义务必须过。固定Bytes3500model，WP64/depth32/30s1024/600行政；shared floatstore2codec globals未迁入（u16不需要FPcodec）。原kernel loops/uint16 lane-arithmetic桥仍欠，原kernel净关闭0。

eight01真实93/99（173.883s），未闭6=两byteprefixinv+highhalfpost+3数学helperensure。三个普通u16storebody与显式新pack body无mathhelper依赖且全部实际关闭；lowhalf post虽局部绿，依赖未闭mathhelper和byteprefix，不算有效闭包。eight01-dependency-review.json列完整actualSMT映射，成功store策略树复制evidence/eight01并核SHA。v6只proof修actualuint8pattern/数学cuts，v5冻结保留。
