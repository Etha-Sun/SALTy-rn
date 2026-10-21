x32-transposec 是当前 manifest 以外的21个实际待证 kernel 之一。本目录只做原行映射缺口的有限诊断，未启动整核。

基线取 integration-wave2/noncomplex/x32-transposec/v07-z3cvc5：proof SHA355235c452370069f0e0aeb272fd3748befe2432f052ed2375fa2eca80c854bd；历史合格控制下 integration_transpose_row 实际0/1。旧v01..v06的异常Alt-Ergo配置不继承。

恢复的 Typed+raw frontend 使用原 model-front share；按原 lock 独立比对68个 share文件全部相同，没有 conversion 的 plus Cint，也没有模型理论修改。运行时另继承 recovered frontend 的全部9975项输入锁。plain/annotated普通与预处理token保持2643，公开spec字节不变。

baseline-v07/formula02 是 none-prover 导出，30.125秒，无raw、0/0，明确不是证明。它给出当前Heap是多层memcpy havoc，load与store后的input和局部vector读需要frame还原。

row-v01 只添加4条checked assertion，原row也单列：

- control01因本agent Why3 Unix socket EPERM，不合格。旧runner曾错误把negative failed记为accepted；原result/raw保留，strict-control-review.json纠正其资格。run_v2.py已修门禁，排除failed negative并扫描执行/导出错误。
- root host control02实际3/4、33.087秒，唯一false timeout、无IPC/export错误、输入未变，因此合格。这不是完整模型一致性定理。
- root host selected01实际1/5、287.587秒，输入未变。仅transpose_input_index通过，output_index/store_point/load_point/原row未闭合。日志含Z3达到1024MiB内存限的失败和SMT timeout，不能把unknown计为通过。旧row净关闭0。

row-v02 是新独立候选，proof SHA5ee000acb9d70fdfe64b1758b98ed6f1d47cbb7efaa402b1c26dad4d91517243。保留原5目标，新增stride range/quotient/signed、load-origin、两项separation和input/vector两项frame，共13个目标。使用原生Wp.havoc（深度2）以及已有全称load/store关系的精确lane实例化；每个分支都必须实际关闭，没有挑选“unassigned”分支。Frama-C实际解析通过，严格patch --fuzz=0重放与annotated逐字一致。预处理2643tokens、普通C、公开spec、shim/model均保持原样。

v02 调度 WP64、SMT30秒/1024MiB、总900秒。root host control01 已严格合格：实际3/4、33.586秒、仅false timeout、execution_errors为空、输入未变。selected01 在900.067秒行政预算处结束（exit124），没有raw，0/0不能算作通过；输入未变。日志中4项目标已Unknown，最终13项目标未形成完整raw，不合并v01与v02计数，不称整核通过。官方内置Havoc/Array/Instance方法来源及适用限制见METHODS.zh-CN.md。


modular-v01 是独立v9审查候选：只为transpose两个真实kernel加入精确哈希合同，所有11条前置条件由原公开域投影，原spec/C/shim/model不变，strict prepare保持2643tokens。公开源域映射、checker差异及负向guard探针见modular-v01/review。合同仍须由实际kernel body、RTE、frame、termination和helper/global闭包证明。

- 同完整unit的controls01合格：3/4、33.245秒，仅false timeout，错误扫描为空、输入未变。
- connections01实际22/22、37.466秒，两次kernel调用的全部11项前置条件都关闭，输入未变。这证明调用没有额外缩小原公开输入域；不证明kernel后置条件。
- rvv-core core01实际6/13、334.808秒，输入未变、执行错误为空。stride三条、load-origin、input-index、vector-frame通过；两个separation、input-frame、output-index、store-point、load-point与原row未证。input-frame四子目标只关闭2项。原row净关闭0。
- 分离wrapper与body使主要失败目标的Qed准备由旧inline的35–40秒降至约1.3–1.7秒；SMT仍未关闭上述目标。诊断结果不能累加成整核。

modular-v02 使用相同v9策略/公开合同/原模型，另建实际body的ghost algebra/span与subrange辅助函数，并把全部新增callpre纳入selected范围；每个helper的完整body需独立检查。只做严格prepare与实际Frama-C解析已经通过，尚未有本版proof结果。proof SHA11bebc8ccf76470b922ff6297382db5c55554d609577d3b8d292e614a13e3702。任何helper未证或callpre未证均保留债务，不把合同当作已知定理。

modular-v02控制与helper的新run（不能同v01计数相加）：controls01合格3/4、32.777秒，唯一false timeout；helpers01的raw完整5/5、2.814秒，包括pa_span、pa_index、ps_subrange与两项assigns。WP日志还单列两项Terminating与两项Unreachable，故控制台9/9不替代raw5/5。三项数学/分离后置条件CVC5分别80/61/52毫秒实际通过，全部输入hash未变、错误为空。core01仍检查19项原cut/row与新增cut/callpre；未形成结果前不把helper通过当作调用已连接。

modular-v02的core回退已定位为打包错误：导出proof.patch只包含neon/rvv/harness，漏带继承的u32_shim.c原证明注释。actual canonical prepared shim因此缺少vsetvl/load/store合同，默认havoc使Mint_12初始stride与Mint_0当前stride失去连接。此前“ghost pointer可能改变分类”只是中途假设，现已撤回。完整记录见modular-v02/packaging-failure.json；helper5/5不能支持core方法效果判断。

modular-v03补齐所有C/H的diff。fresh严格patch重放全部7源逐字等于intended draft，独立canonical恢复后逐字等于实际prepare，记录packaging-audit.json。唯一相对v02 canonical C/H语义注释变化是补回u32_shim.c，且与v01原annotated byte相同。实际none-prover单目标公式重新变为Prove:true，验证根因；仍非整核proof。v03 proof SHA0aee823c26a39cd570d682ceb2256f1b7551641a11717657f888f166ef5428f9，等待独立fresh controls/helpers/core，不继承v02结果。

modular-v03 fresh controls01严格合格3/4、32.746秒；helpers01 raw5/5、3.034秒、errors空/unchanged，core01仍保留至raw。实际none-prover四条callpre公式定位：ps_original/ps_bounds难点是ghost C实参中多层to_uint64，并非helper逻辑不成立。

modular-v04只重构subrange私有ghost接口，传原始尺寸，合同内部用纯逻辑组合区间；其完整body需重新检查。独立fresh严格patch及canonical全部7源逐字审计通过，2643tokens、公开spec/C/shim/model不变，与v03仅rvv.c注释变化。实际none-prover ps_original和ps_bounds都化简true，pa_stride=true，仅pa_bounds剩H<=OS；这属于公式诊断而非整核proof。proof SHA5d1ec83bfedccd2b118b4e23c7111950100d31e654faa4eb897d522f327a0d33，等待fresh controls/helpers/core。

modular-v03最终core01实际10/19、334.222秒；modular-v04最终core01实际12/19、333.696秒，errors空/unchanged。v04完整5/5 helper与4/4新callpre闭合，raw-dim接口恰好解决v03的2条转换callpre；旧原row仍未证，剩7项cut/row债务与v01一致。

clear-preview-v03在tip-only、无外部SMT下，实际clear13条无关二维forall再精确实例pa_index，output_index raw1/1、13.128秒；Script14 tactics/Qed10.1秒。不是整核或原row结果。clear-preview-v04四目标实际1/4、67.097秒；clear-preview-v05原row0/1，两个当前word实例确已触发但无SMT叶子未闭合。v01/v02 preview是CLI/parse setup错误，保留记录不算proof失败。

modular-v05正式冻结这些策略，保留全部19core及真实body债务。core tip-only+显式SMT叶子、depth32；helpers/controls仍all-solvers。sourceguard2643tokens、全部7源逐字fresh replay/canonical与实际Frama parse通过。proof SHA5477c65e1fa05bf5c8b5b9ee1541f3c6b1c0e2803aea81b03d828d1d3aaff6e6，等待fresh实际checks。

modular-v05最终core实际13/19、169.644秒，helper fresh5/5、3.797秒，errors空/unchanged。output_index经14 tactics/Qed9.72秒实际关闭，原row经18 tactics/Qed13.6秒后CVC5仅31ms关闭子结论。原row仍依赖未证point/frame切点，完整链/整核净关闭仍0。剩6项为2sep、input/vector frame、store/load point；vector frame由v04已过回退，tip-only先Havoc产生3分支仅过2，可后续先显式SMT恢复，而非加强前提。

另建普通C修改版rvv-address-pilot-v01，原代码保存在original/，新身份与checker不允许伪标原kernel；普通C仅RVV两地址式+末次无用i guard，NEON/shim/公开spec/domain/模型不改。修改版2638tokens，7文件fresh严格replay/canonical逐字审计通过。LLVM24函数仅test_rvv变化，另外23函数IR相同。264项有限ASan+UBSan转置/输出全span/padding/canary/input回归通过（首次LSan ptrace环境失败保留，第二次只关闭leak detector）。不是全域原新等价证明。先actual pointer9目标再看完整RVV body，原NEON/整核仍待证。详细12处原地址source map与guard合法性见address-normalization-review/review.json。

rvv-address-pilot-v01 host controls01合格3/4、32.689秒。pointers01实际3/9、68.842秒、errors空/unchanged：outer input建立、inner output建立、guard后的input推进通过；6个建立/保持超时。没有改称完整RVV body或原kernel。最早outer-output建立的Init已包含W=bw和dst0=output，但shift_uint32抽象及量化上下文仍阻塞自动SMT。

address-shift-preview-v01是tip-only/no-SMT官方unfold小预览，实际执行clear/unfold，但0/2、非proof失败推断。rvv-address-pilot-v02保持普通C完全相同，新增pointer-only清局部forall+官方地址展开+显式SMT叶子策略，9目标不减，depth64；strict2638tokens、全部7源逐字fresh/canonical及Frama parse过。proof SHA2e1113c7fd134adf54653ce15bd25ff4d2e8ae38f101fe15782dc3f826ff5cd5，等待fresh host控制与指针目标，不继承v01计数。

rvv-address-pilot-v02 host controls01合格3/4、33.272秒。pointers01最终4/9、164.815秒，errors空/unchanged；相对v01新增outer-input保持，仍有5项timeout。原始pointer/int桥及原kernel未关闭，不扩大整body。

entry-heap-symbols03为只读Typed内部符号诊断：实际9975模型输入锁全部一致，精确entry的71次/28种Qed函数身份已导出；前两次模型路径/源路径setup失败保留，均不计proof。entry-heap-clear-v01仅测试最早outer-output建立目标：按真实函数名删去内存valid/separated/linked/framed/chunk假设，保留等式/算术，展开shift。无SMT预览preview01实际19tactics；WP伴生preserved目标因初始化等式guard不匹配，none/0tactics。等待host单目标SMT；180秒预算，不跑body，不新增cut/axiom/public前提。

entry-heap-clear-v01正式entry01仅最早outer-output建立valid：总6.270秒、CVC5 0.119秒、19tactics/Qed2.12秒，errors空/unchanged；保持目标none/0tactics未尝试。此前该建立目标两SMT各30秒超时，现sound clear/unfold实际解除；这是一条VC的诊断净闭，原kernel/完整variant净关闭仍0。原始任务、script19步与精确输入记录entry-evidence.json。不扩整body重复运行。

rvv-address-pilot-v03实际controls01严格合格3/4、32.605秒；pointers01的同9pointer全过9/9、128.444秒，root独立fresh root02再9/9、138.470秒。两个真实raw的goal identity完全相同，18棵真实策略树每步单分支、仅sound clear/unfold、唯一叶全部CVC5 valid，最大63tactics/depth64；source/model/runners before/after全部匹配（9981锁含原9975）。审计pointer-review.json；原首轮审计另保留。只闭合修改版9pointer scope，未称完整RVV或原kernel。

rvv-v03-closure-inventory只读none-prover实际2.610秒。真实RVV6函数闭包Wpo表145项（含12个structural terminates/exits，不等于raw分母），main99、3intrinsic37、2ghost9。11条main caller pre显式列出。下一只检查5callee完整body，300秒/WP32/SMT30秒1024MiB，不动v03、不先跑main/NEON，等实际body后决定caller连接。

v03同源5callee callee01正式32/36、63.750秒，无错误/输入变更，46表项扣10 structural恰为36raw；4pending均为未改m8 strided-store的行值/填充循环保持、mem_access、assigns。其exact4goal packets和实际Qed符号/依赖已保存rvv-v03-closure-inventory/packets。pinned模型源码证实：MemTyped不兼容cast抛Warning.error，CodeSemantics的保护handler用freshvar w代替表达式，地址关系丢失；这是模型缺口证据，不是C反例。不再向该路径补断言。

新typed-stride-pilot-v01独立身份只把m8实际store改typed元素索引，原private合同已有stride%4、正stride/乘积界/valid span，不加任何前件/函数。原v03保持；新candidate不继承9pointer或32/36。strict2632tokens/7源逐字fresh/canonical与实际none145表项通过，先正反controls后仅5callee body300秒/WP32，不跑main/caller/NEON。

typed-stride-pilot-v01 fresh controls01合格3/4、32.599秒；5body callee01实际32/36、64.924秒，同4项仍timeout，errors空/unchanged。所有36goal身份同v03，但新4exact sequents已无不兼容cast及任意w，RTE改为显式shift_uint32(a,to_uint64(v*to_uint64(stride/4)))。该C修改解决模型表达缺失，但没有直接增加通过数；尚需判断量词上下文/嵌套整数转换，caller/main未启动。

typed-stride-rte-clear-v01 root正式单RTE1/1、3.747秒/CVC5 0.43秒、8步、0其他VC、无错误/输入不变，真实script已持久化；无需新增整数辅助lemma。typed-stride-pilot-v02继承此proof策略，仅harness注释变，针对另外3旧store目标添加精确旧forall实例+sound clear/unfold。strict2632/7源逐字与fresh none145表项通过；无SMT preview两个lane实例参数匹配实际goal i（各15tactics）、assigns10步，只是策略匹配诊断。待新controls/selected及完整同snapshot5body36重放，不把旧32与单绿拼数。

typed-stride-pilot-v02 controls01合格3/4、32.873秒。store-core selected01实际7/10、64.354秒：padding保持与assigns目标分别CVC5 Valid，value保持timeout；2项未配置solver的none不算失败。完整5body36未运行，不能把局部成功与旧32相加。

typed-stride-value-array-v01仅value单目标正式array01：4子目标、26tactics，仅3条CVC5 Valid，总raw unknown（9.718秒），保留原结果。第四Same/Same实际script为空；独立no-SMT只读tree导出该叶depth13、locally_proved/fully_proved均true且Prove:true。实际auto-depth64无limit事件。官方源码显示trivial resolve短路不记Qed、process跳过已trivial叶，而统计仍按空results记NoResult；这是调度/统计缺口诊断，不改raw为Valid。证据array-review.json与evidence/array01。新value-array-v02仅调整case策略，first Same直接solver、Diff再Array，preview25tactics/3非平凡叶；等待同180秒单目标host重放。

value-array-v02正式array01单目标Valid，3个非平凡子目标全CVC5过，25tactics、7.883秒、errors空/unchanged；采用完整Same/Diff分支、仅Diff再二分，避免冗余trivial叶的统计缺口，不改WP/模型。统一typed-stride-pilot-v03已冻结proof9e0cd32b…；strict2632tokens与7源逐字审计通过，fresh none145/46与v02完整ID相同。等待controls后同snapshot完整5body36及独立fresh重放，不能累加旧结果。

typed-stride-pilot-v03 controls01合格3/4、33.438秒；完整callee01在300.094秒预算终止，exit124、最终raw0/0，36条非structural全部缺记录，errors空/unchanged，属于行政停止而非36proof失败。官方调度源码确认全局SMT先于每个策略节点，造成反复30秒消耗。v04冻结proof bf7dc02d…，仅proof/runner改tip全局+所有leaf显式SMT，完整scope/预算不变；实际46callee hint顺序及145目标身份已审，strict2632/7源逐字通过。等待fresh controls/完整36，不继承旧局部计数。

typed-stride-pilot-v04正式同快照完整5callee callee01全36/36、15.892秒；root02独立fresh再36/36、15.530秒。两轮精确36集合、全部before/current输入锁、tip调度、5个函数ensures、真实策略全部必要叶均独立重算通过，完整scripts/raw持久在evidence/body-callee01-root02。四项定制策略25/15/8/10步，加subrange专用1步，不再拼旧32与单4。修改版的该5body闭包成立，main/caller/NEON和原程序关系仍未证。

同一v04冻结源新增独立check_main.py门控两次36及controls后，完整RVV main99表项/预期97raw，300秒/WP32/30秒1024MiB。global tip，CLI RteLeaf作为最后fallback；实际readonly hint审计逐99项确认specific源hint优先、RteLeaf最后，11caller齐全，不筛掉51前驱。尚待host运行，未声称完整main通过。

v04完整main01实际exit0、254.413秒、83/99（含terminates/exits两项实际raw并Valid），8/11callpre。10012 before/current锁一致，无执行错误。原runner预估97的分母错误已在main-review.json明确纠正并保留原runner/raw；16真实pending=10timeout+6unknown，main未闭。完整脚本/raw/runner快照已持久evidence/main01。新load-valid-v01只做allocation建立/保持+load两callpre共4项，plainC/spec/模型不变，no-SMT预览精确4/14、37、40tactics，待host实际SMT；不称全部前驱闭链，不改v04live。

load-valid-v01正式load01完整4/4、32.783秒，10007锁与14/40/37步真实树全部审计，保守传递闭包其他11项pending不删。新v05仅proof策略迁移并按exact product<=PTRDIFF_MAX匹配store stride，strict2632/7源逐字通过、none145/46 ID一致；首轮36/36、14.364秒已独审，新fresh/full99等待host结果，不称新kernel。
