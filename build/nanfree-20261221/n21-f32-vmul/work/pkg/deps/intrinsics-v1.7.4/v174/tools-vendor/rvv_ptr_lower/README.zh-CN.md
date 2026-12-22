# rvv_ptr_lower：RVV intrinsic 的确定性指针化改写

当前交付：v1.23.10（待监督者合并）。末尾 v1.23.10 节（R58：宏展开产生的 `do { } while (0)` 不再使某个文件整体被拒绝）补充 v1.23.9 节（R64b、R67，opt-in）补充 v1.23.8（`--lp64-view`）、v1.23.7（R17b）、v1.23.6（R66 扩展）、v1.23.5（R66）、v1.23.4（R65）、v1.23.3（R62–R64）、v1.23.2（R61）、v1.23.1（R59 比较器修复、R60）、v1.23（R59）与 v1.22（R54–R58）；v1.21 的 R53 符号性选择仍然有效；各节优先于历史版本说明。

2026-11-04。用户要求：为绕开 QCP 的按值 struct 缺陷而做的源码改写，必须由工具链中的规则式确定性工具完成，不由 LLM 或 worker 手改。最终呈现时，`impl/` 放两份原版代码（NEON A 与 RVV Bopt），证明目录放本工具改写后的程序。

## 为什么需要

在数组字段向量表示下（支持 VLEN512 及多 VLEN 的前提，见 `research/project-plan-20261102/rvv-array-vector-probe-20261104/`），QCP 2.1.4 对按值传递的向量有两个缺陷：

- 按值参数加写堆，会残留旧资源；
- 按值返回的临时对象不会释放。

指针形式（`f(&out, &in, …)`）已在 probe 1 中端到端证通。本工具把 kernel 中所有向量值的传递改成这种形式。

## 做法

- **由类型驱动，不靠文本猜测。** 用固定的 zig clang 20.1.2 得到原文件的带类型 AST，以节点种类和"是否为 RVV 内建类型 `__rvv_*_t`"决定每一处改写。
- **只改涉及向量值的语句。** 其余字节（注释、格式、宏）原样保留。clang 给的是字节偏移，文件按 latin-1 读写，保证逐字节往返。
- **拒绝而不是猜测。** 规则表之外的任何构造都会使工具报出明确的拒绝原因，不会静默跳过。
- **结果确定。** 同一输入总是得到同样的输出。临时变量按出现顺序编号为 `qcpv_tN`，指针形式操作统一命名为 `qcp_p_<去掉 __riscv_ 的原名>`，拷贝命名为 `qcp_p_copy_<类型>`。

解析配置在 `config.json` 中，与 SALTy/sol-pipeline RVV harness 的 prelude 相同。有两个固定 profile：`xnn`（包含 microparams.h）和 `self`（kernel 自带 params 定义时使用），按顺序尝试，第一个能干净解析的生效，并记录在日志里。

## 规则表

| 规则 | 原形式 | 改写后 | 语义依据 |
|---|---|---|---|
| R1 | `T v = f(args);` | `T v; qcp_p_f(&v, args');` | 声明加初始化等于声明后赋值；向量没有 const 以外的限定 |
| R2 | `T v = u;` | `T v; qcp_p_copy_T(&v, &u);` | 同上；拷贝就是值拷贝 |
| R3 | `v = f(args);`，`v` 不是 f 的直接向量参数 | `qcp_p_f(&v, args');` | 先求值实参，再写 v |
| R4 | `v = f(args);`，`v` 是 f 的直接向量参数 | `T t; qcp_p_f(&t, args'); qcp_p_copy_T(&v, &t);` | 消除输出与输入的别名，shim 合同不需要别名版本 |
| R5 | `v = u;` | `qcp_p_copy_T(&v, &u);` | 值拷贝 |
| R6 | 实参中嵌套的向量值调用 `g(...)` | 按从左到右顺序提到语句前的新临时变量 | 安全条件由 check_lifts 检查，见下文 |
| R7 | 向量变量实参 `u` | `&u` | 只读借用 |
| R8 | 结果不是向量（store、标量提取等）但实参含向量的调用 | `qcp_p_f(args')`，仍是表达式 | 同 R7 |
| R9 | 改写后变成多条语句，且原语句是 if/else/for/while/do 的单语句体 | 外面加 `{ … }` | 原单语句不可能是声明，加块不改变作用域含义 |
| R10 | `if`/`switch` 条件需要提升 | 提升出的语句插在 `if`/`switch` 之前 | 条件只求值一次 |
| R11 | R1/R2 中带 `const` 的向量局部变量 | 去掉 `const`，逐处记录 | 变量改为经指针初始化；之后只读 |
| R12 | kernel 文件内定义、宏体含向量代码的宏的调用处 | 替换为 clang 预处理器给出的展开 | 只保留这些宏的 `#define/#undef`，其余指令全部置空，因此头文件宏（`UINT32_C`、`XNN_*`、`assert`）不展开，留给真实编译处理。宏定义行替换为同行数的注释 |
| R13 | `T a = x, b = y;` | 每个声明符一条声明，顺序不变 | C 按顺序初始化声明符，每个声明符从自身之后开始可见 |

| R14 | 内联汇编只含对齐指令（`asm volatile(".balign N")`、`.p2align`、`.align`），且没有操作数和 clobber | 替换为空语句和注释 | 这条指令只影响指令布局，对 C 语义没有影响。其他形式的 asm 一律拒绝（ASM） |
| R15 | `do S while (OP v REL e);` 或 `do S while (OP v);`，其中 OP 是 `++` 或 `--`，v 是普通变量，e 没有副作用且不含 v，循环体中没有作用于本循环的 `continue` | `do { S v -= 1; } while (v REL e);`（`++` 时为 `v += 1`），或条件为 `(v)` | 条件在每轮 S 之后恰好求值一次，所以把它的副作用移到循环体末尾，求值顺序不变。其余带 `++`、`--` 或赋值的循环条件一律拒绝（NORMCOND） |

| R16 | 在 do-while 循环体中（不跨越内层 for/while），单独成句的 `++v;`、`--v;`、`v++;`、`v--;` | `v += 1;` / `v -= 1;` | 语句的值不被使用，四种写法等价。QCP 2.1.4 在 do-while 中处理 `unsigned long long` 的 `--n;` 会失败，而 `n -= 1;` 可以（W9 发现，v1.2 加入）。只作用于 do-while 内部，已证明 kernel 的程序文本不受影响 |

| R17 | 函数内带常量初始化的 `static const` 数组（可带 `XNN_ALIGN(n)`） | 去掉 `static` 和对齐属性，成为普通的局部 `const` 数组 | 数组只读，每次调用读到的值相同；对齐不影响 C 语义。数组可能被返回、存入非局部左值，或传给非 intrinsic 的函数时拒绝（STATIC）。"intrinsic" 的判断：名称以 `v` 或 `__builtin` 开头（v1.4 起，只看名称）；名称以 `_mm` 开头（x86，v1.5 加入）的，**必须从 clang AST 确认**被调函数是编译器内建（隐式声明或 `__builtin_` 开头），或其声明所在文件位于 clang resource include 或 libc include 目录（即 `immintrin.h` 一类的系统 intrinsic 头文件）。kernel 文件里自己定义或只声明的 `_mm*` 函数，不管名字如何，一律拒绝（STATIC，说明"不是内建、也不是系统头文件里声明的"）。因此在 `--preprocessed` 单元（头文件已内联，无系统头位置）里，`_mm*` 一律无法确认而被拒绝。`immintrin.h` 里的 `_mm*` 只做值运算和按指针 load/store，不保存传入的地址。QCP 2.1.4 不支持函数内的静态存储变量（W9 发现，v1.3 加入；`_mm` 前缀由 W02 在 avx-u16 上发现，v1.5 加入，11-07 起加 AST 确认）。**已知局限：** `v`/`__builtin` 前缀仍只看名称，kernel 里用户自定义的 `v*` 函数同样会被放行；RVV/NEON 输出必须与 v1.4 逐字节一致，所以没有一并收紧 |
| R18 | 初始化列表末尾多余的逗号 `{…, x,}` | `{…, x}` | 纯语法改动。QCP 2.1.4 无法解析末尾逗号（v1.3 加入） |

| R19 | 注释和字面量之外的 GNU `__restrict`、`__restrict__` | C99 `restrict` | 两者语义相同；QCP 2.1.4 只接受 `restrict`（W19 发现，v1.4 加入） |

| R35 | `for (I; C; a, b) { S }`（逗号增量，任意个表达式；所有 ISA） | `for (I; C; ) { { S } a; b; }` | `for` 的增量在每轮 S 之后、下一次求 C 之前恰好执行一次，且按从左到右顺序；搬到循环体末尾，顺序不变。S 外面再套一层块，S 里的声明既不遮蔽增量里的名字，增量也看不到 S 的局部。**拒绝：** 体里有作用于本循环的 `continue`（原来 `continue` 会执行增量，搬走后会跳过它；内层循环自己的 `continue` 不算，`switch` 不拦截 `continue`）；体不是块；增量在宏里（MACRO）。单表达式增量不动 |
| R36 | `while (e)`、`for (; e; )`、`do … while (e)`，`e` 是裸的整型或指针型条件（所有 ISA） | `e != 0`（`e` 不是主表达式/后缀表达式时写成 `(e) != 0`） | C 对条件的定义就是与 0 比较。不改的条件：比较、`&&`、`\|\|`、`!`、整数字面量、空条件。R15 产生的 `while (v)` 同样写成 `v != 0`。原因是 QCP 2.1.4 的 32 位截断缺陷，见 v1.12.1 一节。条件在宏里则拒绝（MACRO） |
| R34 | 块内 `const float x = <字面量>;`（可带 `+`/`-`），x 的地址只被 `*(uint32_t*)&x` / `*(unsigned int*)&x` 取用，字面量的值恰好是一个 binary32（所有 ISA） | 该处整个 `*(uint32_t*)&x` 换成 `(uint32_t)0x<bits>u`（`unsigned int` 同理） | 两边都是同一个编译期 32 位值，省掉类型双关（QCP 不支持）。字面量不是精确的 binary32（如 `0.1f`）、变量非 const / static / 不是 float、地址另有用途、初始化不是字面量、目标类型不在白名单（如 `int32_t`）时不改（交给后续规则或拒绝）。宏实参里的双关用实参词元的拼写位置定位。来源：HVX 的 `XNN_SIMD_CONST_F32`（f32-hvx.h:30-32） |
| R39 | `do { S } while (0);`（文本形式，或函数式宏的一次调用，宏展开恰好是 `do { S } while (0)`；所有 ISA） | `{ S }`（连同 `;`） | C11 6.8.5.2：循环体恰好执行一次。**拒绝：** S 里有绑定到本循环的 `break`/`continue`（内层循环、`switch` 里的 `break` 不算；`continue` 不被 `switch` 拦截）；体不是块；`do`/`while` 周围有注释或不常见的拼写。宏形式先由 clang 预处理器展开该宏（只定义这几个宏）。名字：监督者队列里叫 R38，与本工具已有的 R38（X-C 死原型删除）重名，故称 R39。来源：`_MM_TRANSPOSE4_PS` |
| R40（x86、HVX；`enable_r40`，仅非 `--preprocessed`） | 头文件宏 `XNN_SIMD_CONST_F32`、`XNN_SIMD_CONST_F32_FROM_INT32`（HVX 另有辅助宏 `XNN_SIMD_CONST_F32_VARNAME`）的调用，展开恰好是一或两条 `const T v = e;` 声明 | 在源文本里展开（紧随的 `;` 并入展开自带的 `;`） | 与 R12 同样由 clang 预处理器展开，只展开 `r40_macros` 白名单里的名字；展开不是上述形态则拒绝（R40）。解除 W19、W13（FMA3）的阻塞 |
| R41（x86，`--preprocessed`，`enable_r41`） | 头文件宏 intrinsic 展开出的 `((T)__builtin_ia32_xxx((__vNN)(T)(a), …, (int)(imm)))`，形态与目标自己的 `-dM` 里 `_mm*` 宏体逐项吻合 | `_mm…(a, …, imm)`（缺原型时在函数前补一条原型） | 映射表从目标的 `clang -E -dM` 机械生成（多个宏对应同一内建的丢弃）；与宏体不吻合的调用不动（在后续 X-C 里 fail closed）。每遍折叠最内层，最多 8 遍。来源：真实的 f32-vabs/vcopysign AVX 预处理单元 |
| R42（X-C） | 块内声明 `T a, b = e, c;`，各声明符都是同一向量类型的变量（可带 `const`） | `T a; T b = e; T c;` | 声明符是顺序求值的，拆开后后一个初始化式照样看到前面的变量；不是 `T name[ = init]` 形态的不动，由 R31 拒绝。来源：`_MM_TRANSPOSE4_PS` |
| R43（全 ISA，在 R28 阶段；`enable_r43`） | 主文件里的十进制浮点字面量，小数点后没有数字：`0.f`、`-0.f`（对 `0.f` 取负）、`1.e3f`、`2.` | 小数点后补一个 `0`：`0.0f`、`-0.0f`、`1.0e3f`、`2.0`（后缀 f/F/l/L 保留；十六进制浮点不动，仍归 R28） | C11 6.4.4.2：小数部分可省略，两种写法是同一个 token 的值和类型。QCP 2.1.4 把 `-0.f` 的实数字面量打印成 `(0.)`，Coq 读不了（`Lexer: Undefined token`），goal 文件不能编译；`-0.0f` 打印成 `(0.0)`，得到 `fp32_neg (fp32_of_real 0.0)`，即负零。宏体里的字面量只改一次，宏实参里的字面量按展开位置（spelling）改。解除 W15 的 G6（check.py 里的 `sed`）。来源：W15 vcopysign |
| R44（NEON；`enable_r44`） | 未初始化的 tuple 局部变量 `T xN_t v;`（N=2..4），只以 `v.val[k]`（k 为常量，k<N）和整体实参的形式出现；整体实参只传给 `vqtbl*/vqtbx*/vtbl*/vtbx*` 查表 intrinsic，其原型（无函数体）在主文件里；只有整体传给这类（主文件里有原型的）查表 intrinsic 的变量才是候选，其余的 tuple 局部变量不碰 | 声明变成 N 个分量局部变量 `T_t v_0; … v_{N-1};`；`v.val[k]` 变成 `v_k`；查表调用的 tuple 实参 `v` 变成 `v_0, …, v_{N-1}`；被调原型的 tuple 形参同步改成 N 个分量形参 | `{ T val[N]; }` 恰好是 N 个独立的向量变量，用法限制在这两种形式时，整体复制、填充都不可观察（C11 6.5.2.3、6.5.2.1）；未初始化的分量保持未初始化。拒绝（R44）：static/extern 或多个声明符；分量名已被占用；声明文本不是精确的 `T v;`；索引不是常量或越界；`.val` 的类型不符；任何其他用法（取地址、整体赋值、sizeof、`v.val` 当数组用）；被调函数不是查表 intrinsic、没有原型，或在文件里有函数体；对被调函数的引用没有全部转换（引用数必须等于转换的调用数）；原型里 tuple 形参的位置与已转换的实参位置不一致。已初始化的 tuple 局部变量和 tuple 形参不处理。来源：W26 x32-transposec-4x4-tbl128 |
| R45（全 ISA；`enable_r45`，在规范化之前） | 函数内的 `static const float/double NAME[N] = {字面量};`（可带前置 `XNN_ALIGN(n)` 和结尾逗号），从不被写，地址只传给系统 intrinsic，初始化式只含字面量 | 变成文件作用域的 `static const T qcp_<函数>_NAME[N] = {…};`，放在该函数之前；`XNN_ALIGN(n)` 和结尾逗号去掉，引用改名 | 同样的生存期（整个程序）、内容和只读用法，只是可见范围不同。QCP 2.1.4 不能解析函数内的 float 数组，也不能解析 `XNN_ALIGN`/`__attribute__` 和结尾逗号，但接受文件作用域的 `static const float` 数组。仍由 R17 处理的：非 float/double 的 static 数组。拒绝（R45）：地址逃逸（复用 R17 的 `static_escape_check`）、初始化式不是字面量、多个声明符、新名字已被使用、前置文本不是 `XNN_ALIGN(n)` 加存储类/类型关键字、有别的属性或对齐说明符、引用写在宏体里。对齐被去掉不是 C 语义，见 REPORT 第 12 轮的决定项。来源：W09 velu AVX2 |
| R46（x86 与 NEON 的 R29/R30/X-C） | 函数式宏 intrinsic 写在另一个宏 intrinsic 的实参里（`_mm256_cmp_ps(_mm256_shuffle_ps(a, b, 0x44), c, 1)` 之类） | 在外层宏调用的文本里按名称和次序找到内层调用的文本区间，用主文件里实参 token 的位置校验后，按嵌套调用处理（纯函数则由 R29 提升到前面的临时变量） | 宏展开出的 AST 节点只带头文件位置；区间由名字加次序确定，再逐个核对内层实参 token 是否落在区间内，核对不上就拒绝并写明原因（"expansion could not be located"），不猜。名字出现在注释里、同名宏嵌套多次、宏体里的宏，都有夹具。解除 W25 qs8-vadd 的 AVX2 mul32 单元（0 个拒绝） |
| R47（X-C，x86 与 NEON；`enable_r47`，缺省开） | 向量类型的局部变量，声明时没有初始化式，并且按求值顺序第一次出现是被读取（intrinsic 的实参、拷贝源、返回值）；第一次读取必须在声明所在块的直接子语句里，路径上只有调用、隐式转换、括号、声明初始化、返回和普通赋值的右侧 | 在声明之后插入 `qcpo_vindet_<元素类型><lane 数>(&v);`（例如 `qcpo_vindet_u8x16(&v_3);`），并在宿主头文件生成空宏、在 `*.proto.h` 生成原型和合同文本、在 `lowering.json` 的 `xc.vindet` 记录合同 | **建模假设，不是等价改写。** 变量的其他引用有取地址、`sizeof`、成员访问等；第一次读取在宏体里、在控制流或嵌套块里、在 `?:`、逗号等表达式下；名字 `qcpo_vindet_*` 已被占用；元素类型不确定（x86 整数寄存器 `__m128i` 等，NEON 的 float16/poly）。第一次出现是写入的变量不处理也不拒绝 |
| R48（全 ISA；`enable_r48`，缺省开；在 R23 之前） | 普通代码块里，单个声明符的指针局部变量，初始化式恰好是 `cond ? *cursor++ : fallback`；cursor 是非 volatile 的普通局部变量（不是形参、不是 static/extern/全局、不是成员），地址在函数里从未被取过，在整条语句里只出现这一次；cond 与 fallback 无副作用（只含变量、常量、字面量、算术/比较/逻辑运算、解引用、下标、成员访问、转换，不含调用、赋值、自增自减、volatile）且不提到目标变量；目标变量是指针类型（非指针目标不是候选，留给 R23）且没有顶层 const/volatile/restrict、没有存储类、声明头是纯文本 `<类型> 名字 =`；`?`、`:`、`;` 之间只有空白，所有部分都不来自宏 | 声明保持原位置与类型，紧接着 `if (cond) { r = *cursor; cursor += 1; } else { r = fallback; }` | 上述任一条不满足（含多声明符、嵌套三目、自增在假分支、前置自增、`--`、for 头里的声明、宏、注释夹在中间、顶层 const 目标）一律拒绝（R48，写明原因）；没有 `*p++` 形态的三目初始化式、以及赋值形式 `a = c ? *i++ : i0;` 都不是 R48 的形态，不处理，仍由 R23 按原样拒绝 |
| R49（全 ISA；`enable_r49`，缺省开；在 R23 之前） | 显式 cast（`CStyleCastExpr`）的类型名里的 `restrict`（也含 GNU 拼写 `__restrict`、`__restrict__`，R19 本来就把它们当成同一个限定），写在主文件文本里（含主文件里宏体或宏实参里的 cast，每个书写位置只改一次，对所有展开同样生效）；类型名的括号是 `(` … 与它配对的 `)` | 删掉类型名里**所有层**上的 `restrict`（`(const float**restrict)` → `(const float**)`，`(T * restrict * restrict)` → `(T * *)`，函数指针类型的形参里的 `restrict` 同样删），连同它后面的空白；const、volatile、指针层数不变；每个 cast 记一条事件（前后文本）；改写后重新解析，所有显式 cast 的类型（去掉 restrict 和空白后）必须与改写前相同，否则拒绝（INTERNAL） | 不改的东西：形参、局部变量、文件作用域声明、typedef、结构成员、`sizeof` 里的类型名、复合字面量 `(T){…}`、字符串、注释、标识符 `restricted`；经 typedef 或展开成限定符的宏带进 cast 类型名的 restrict（不在 cast 的文本里）不改 |
| R51（全 ISA；`enable_r51`，缺省开；在 R23 之前） | 写在主文件文本里的 `__builtin_expect(e, c)` 与 `__builtin_expect_with_probability(e, c, p)`，且：被调函数是 clang 的隐式内建声明（程序里自己声明/定义同名函数的一律拒绝）；`c`、`p` 是常量表达式；`e` 的类型是整数、bool 或指针；这个调用（经括号和隐式转换）是 if/while/do/for 的条件、`?:` 的条件、`!`、`&&`、`||` 的操作数，或 `==`/`!=` 的操作数且另一边是整数字面量 | `(e)`（`e` 的文本原样复制，所以仍恰好求值一次） | 用在条件以外的位置（算术、实参、返回值、与非字面量比较）、`e` 是浮点类型、提示不是常量、用户自己声明的同名函数、参数个数不对：一律拒绝（R51，写明原因）；宏展开出来的调用（例如头文件里的 `XNN_LIKELY`）不是主文件的文本，不处理 |

R14、R15 是 QCP 前端规范化，在 v1.1（2026-11-05）加入，**对两侧都适用**。QCP 2.1.4 不能解析内联 asm，也不能解析出现在表达式里的前置自增/自减（作为独立语句可以）。用 `--isa neon` 时，只对 NEON A 做规范化，不做向量改写。NEON 侧的差分测试由 `validate_neon.py` 完成：原版和规范化后的 A 分别编进上游 harness，在 qemu-aarch64 上运行，要求输出完全相同。

### v1.5 新增规则（2026-11-06）

| 规则 | 原形式 | 改写后 | 语义依据 | 拒绝条件 |
|---|---|---|---|---|
| R20（仅 `--preprocessed`） | 预处理后单元中顶层的 `static inline` 函数（含前置 `__attribute__`），同时满足：(a) 没有任何其余顶层声明（自身除外）引用它；(b) 它的任何一个声明都不带会让函数不经引用也可能执行或保留的属性（constructor、destructor、used、retain、weak、weakref、alias、ifunc、asm 标签） | 删除该函数的定义和它的原型声明；删除后重新判断，直到不动点。**不满足的一律保留**，`normalization.json` 的 `r20_retained` 逐个记录保留原因（`attribute: …`、`referenced by …`、`not reachable from any reference outside the static inline set: reference cycle kept conservatively`） | 未被引用的、无特殊属性的内部链接函数没有可观察行为，删除后其余函数的行为不变。引用包括：`DeclRefExpr`（调用、取地址、存入函数指针、各种初始化器都算；引用来自任何顶层声明，不限于主文件）、`__attribute__((alias("f")))` 的目标、`__attribute__((cleanup(f)))` 的函数；自引用不算；互相引用且都无外部引用的函数，保守地不删（不做可达性分析）。QCP 2.1.4 前端会被未引用的 `static inline` 函数击倒（"record initializer: local address not found"），而 `f32-avx-base.h` 带着大量未用 wrapper（W02 发现 15） | 要删的函数位于宏展开之内（MACRO）。非 `static`、非 `inline`、被引用的函数不会被删，不是拒绝 |
| R21（仅 `--isa x86`，由 `config.json` 里各 ISA 的 `enable_r21` 开关控制） | 同一个调用的多个实参是同一个按值向量变量 `v`（`op(v, v)`、`op3(v, w, v)`）；该调用恰好是整条表达式语句、单个声明的整个初始化式，或 `x = call;` 的整个右端 | 在该语句之前插入 `T qcpv_dupN = v;`；第 2 次及以后出现的 `v` 换成 `qcpv_dupN`（每个多余出现一个新临时变量，`T` 是变量类型的拼写） | 语句开头读 `v` 与调用求值时读 `v` 得到同一个值：语句里除调用本身外没有别的求值，实参里没有调用和赋值，`v` 不会中途改变（`x = op(x, x)` 的赋值发生在调用返回之后）。QCP 不能把同一变量的资源分给两个形参（"Cannot derive the precondition"，W02 发现 9）。向量判定见下 | 调用嵌在更大的表达式里；在 if/while/for 的条件或头部；是无花括号的循环体；一条语句里有多个这样的调用；实参含调用或赋值；需改写处位于宏展开之内（MACRO）。拒绝码 R21 |
| R22（所有 ISA，只加注释） | 调用用户自定义函数 W（定义不在编译器或 libc 的头文件目录内）：W 有按值向量形参，且 W 直接或经被调函数调用了名称匹配 `heap_write_regex` 的函数 | 紧接调用表达式插入 `\n/*@ where p=&v, … */\n`：每个按值向量形参 `p` 一个绑定，`v` 是对应实参变量名 | 按值向量参数加写堆会在 QCP 里留下陈旧资源；`&(arg)` 的取址与按值传入的拷贝等价，`where` 注解让 QCP 把形参资源绑定到实参变量的存储。只加注释：自检要求去掉注释后插入前后的 C token 序列逐一相同，否则报 INTERNAL。调用后已紧跟 `/*@ where` 时不重复插入（幂等） | 按值向量实参不是普通变量（如 `st(o, make())`）；形参没有名字；调用位于宏展开之内。拒绝码 R22 |

补充说明：

- **向量判定（R21、R22）** 由 `config.json` 里每个 ISA 的 `vector_type_regex` 决定：类型的拼写或脱糖后的拼写（去掉 `struct`/`union`、`const`/`volatile`、`__attribute__`）匹配该正则，或脱糖拼写带 `__vector_size__`、`neon_vector_type`、`ext_vector_type` 属性。指向向量的指针和向量数组不算向量。
- **`heap_write_regex`（R22）** 按 ISA 配置，是被调函数名的白名单，不靠函数体文本猜测。x86：`^(?:(?:qcp)?_mm\d*_\w*(?:store|stream|maskmove)|(?:memcpy|memmove|memset)$)`；NEON：`vst*`、`qcp_vst*` 与 `mem*`；RVV：`__riscv_vs{e,se,oxei,uxei,seg,sseg}<n>` 与 `mem*`。
- **处理顺序：** R12（仅 RVV）、R40（x86/HVX，非预处理）、R39 宏形式（非预处理）、R41（x86 预处理）、R20（仅 `--preprocessed`）、R25（仅 `--entry`）、R33 规划（x86 `--preprocessed` 且 `enable_xc`）、R23/R23b、R14–R19、R27、R35、R36、R39 文本形式、R34（`normalize`）、R28、R29（x86、NEON）、R21（x86；NEON 用 X-C 配置时）、R42（X-C）、X-C（x86；v1.12 起 NEON 可选；v1.12.1 起含 G-R24w）及其末尾的 R38、R30（x86 且未开 X-C，取代 R22）或 R22；每步之后重新解析。日志里的 `line` 是该步骤输入文本中的行号。`--isa rvv` 与 `--preprocessed` 不能同用（R12 需要宏文本）。
- **R21 只对 x86 开启：** RVV 是指针形式，NEON 在旧证明中没有遇到这个问题，E1 已有证明建立在 v1.4 的输出上。`enable_r21` 在 `isa.rvv`、`isa.neon` 为 `false`，`isa.x86` 为 `true`。关闭时 R21 完全不运行（RVV 的 35 个 kernel 和 NEON 的 40 个文件与 v1.4 逐字节相同，只有版本串不同；RVV 若开启 R21，f32-vlrelu、f32-vrndne、qs8-rsum 会被改写，这是关闭的原因）。
- **R22 对 XNNPACK 原版源文件：** 不预处理时，`xnn_storeu_f32(output, vy)` 之类对头文件 wrapper 的调用在 kernel 里加注释；wrapper 本身在头文件里，不动。直接调用 clang 头文件里的 `_mm256_storeu_ps` 不算 wrapper 调用。

### v1.6 新增规则（2026-11-06）

| 规则 | 原形式 | 改写后 | 语义依据 | 拒绝条件 |
|---|---|---|---|---|
| R23（所有 ISA） | 一条语句里恰有一处带自增/自减的解引用 `*p++`、`*p--`、`*++p`、`*--p`：语句是单个声明符的带初始化式声明 `T v = e;`，或 `x = e;` 的赋值语句（`e` 含该处），且语句是复合语句的直接子语句 | 后置：`*p++` 的 `p++` 改成 `p`，语句的 `;` 之后同一行插入 ` p += 1;`（`--` 为 `p -= 1;`）。前置：`++p` 改成 `p`，语句之前插入 `p += 1; ` | C11 6.5.2.4：`p++` 的值是 `p` 的旧值，副作用在下一个序列点之前完成。语句里 `p` 只出现一次，所以语句内没有其他读写 `p` 的求值，也没有未定序问题；`p` 是普通局部变量或形参，不是 volatile，地址从未被取，没有别名能在语句内观察 `p`；因此在语句后（后置）或语句前（前置）更新 `p`，与原语句的结果和 `p` 的最终值相同。从站点到语句根的路径上只允许值运算（类型转换、括号、下标、成员、`- + ~ ! *`、算术/比较/位运算二元算符），没有求值顺序或短路。QCP 2.1.4 不能解析表达式里的 `p++`（`s8-rmax-neon-u32-acc2` 的 `const int8_t vt = *input++;`） | 全局/函数内静态/volatile/成员表达式的 `p`；`&p` 在函数里出现；`p` 在同一语句里再次出现；站点在 if/while/do/for 的条件、for 初始化式、无花括号的循环或 if 体、case 标号语句、return、`=` 的左端、复合赋值、裸表达式语句里；路径上有 `?:`、`&&`、`||`、`,`、调用实参；一条语句里有多个这样的解引用（含多声明符）；站点位于宏展开之内（MACRO）。拒绝码 R23 |

- **R23 在 normalize 之前运行**，所以条件里的 `*p++` 等先由 R23 给出明确的拒绝原因，而不是被 `normalize` 的其他规则抢先拒绝。
- **R23 严格拒绝：** v1.6 对 `*p++` 作调用实参、`?:` 分支、多声明符等场景不改写而是拒绝（见 REPORT 的监督者决策项）。v1.5 下未拒绝的 RVV f32-gemm-minmax、f32-igemm-minmax、NEON f32-maxpool、f32-argmaxpool，v1.6 因此被拒绝。
- **测试：** `rule_tests.py` 含 R23 的 11 个正例（编译后与原版在宿主上执行结果相同）和 28 个负例；`validate_r23_target.py` 对 `s8-rmax-neon-u32-acc2.c` 做 qemu-aarch64 差分（含负控）；`validate_neon.py` 对被 R23 拒绝而没有规范化输出的 kernel 记为 `NO-NORMALIZED`。

### v1.9 新增规则 R28、R29、R30（2026-11-07）

来源：W10 的 f32-vsigmoid-avx 和 f32-velu-avx2 报告。版本串 `rvv_ptr_lower 1.9.0`。

| 规则 | 适用条件 | 改写 | 语义依据 | 拒绝（拒绝码） |
|---|---|---|---|---|
| R28（所有 ISA） | 主文件中的十六进制浮点字面量（含宏体里被使用的；每个字面量只改一次）；其他文件（头文件）里的字面量不动 | 换成精确的十进制展开，后缀和类型不变（无后缀仍是 double）；工具内读回：把新字面量按其类型解析，与原字面量逐比特比较，不等则报 INTERNAL | 十六进制浮点字面量的值是精确的二进制有理数；其十进制展开是同一个实数，同一类型下转换结果相同（无舍入发生）。QCP 前端不解析十六进制浮点 | 字面量在其类型里不能精确表示（float 的 `f` 后缀需要超过 24 位尾数、低于次正规格点、超出范围；double 无后缀同理）；long double；宏体里被使用的字面量不精确（R28）。比"四舍五入到 binary32"严格 |
| R29（`enable_r29`，x86 开） | 调用 `f(…, g(…), …)`，`g` 是纯调用（纯内建 intrinsic 或无副作用的用户函数）且返回普通类型名；`f` 若写内存必须保持最外层 | 深度优先，从左到右，把每个嵌套纯调用提到同一复合语句里、该语句之前：`const T qcpv_hN = g(…);`，原处换成 `qcpv_hN` | 纯调用的求值只依赖实参，且无副作用，所以相对其他子表达式的求值顺序不影响结果；提升后各调用仍按原来的深度优先、左到右顺序求值，实参先于外层调用求值（C 保证）。从调用到语句根的路径上没有 `?:`、`&&`、`||`、逗号、`sizeof`，所以被提升的调用在原程序里一定被无条件求值恰好一次 | 路径上有 `?:`/`&&`/`||`/逗号/`sizeof`；被调函数不是纯的（未知外部函数、写全局或内存的用户函数）；语句里别处有赋值、自增、复合赋值或其他不纯调用；调用在 if/while/for/switch 的条件或头部、无花括号的循环或 if 体；声明含多个声明符；结果类型不是普通类型名（如指针）；语句表达式；宏 intrinsic 的实参里有函数式宏、其替换体看起来像调用（R29） |
| R30（`enable_r30`，x86 开；其他 ISA 开关默认关） | 调用的实参里有按值向量变量；每条语句至多一个这样的调用，向量实参都是普通变量；不在控制语句头部；对纯向量被调函数同样适用（R22 只覆盖会写堆的用户函数）；x86 上 R30 取代 R22 | 紧接语句的 `;` 之前插入 `/*@ where <形参名>=&<变量>, … */`，形参名取自被调函数声明（编译器头文件的名字，如 `__a`、`__b`、`__c`、`__m`、`V`、`V1`、`V2`）或宏参数表（`_mm256_cmp_ps` 为 `a`、`b`）；标量实参不绑定 | 只加注释：自检要求去掉注释后前后 C token 序列逐一相同，否则报 INTERNAL；`where` 让 QCP 把形参资源绑定到实参变量的存储。语句上已有相同的 `where` 则不重复（幂等）；已有不同的 `where` 则拒绝 | 向量实参不是普通变量（解引用、数组元素、调用结果）；一条语句里有多个带向量实参的调用；调用在控制语句头部或无花括号体；多声明符；语句表达式；宏 intrinsic 嵌在另一个宏的实参里；已有不同的 `where`；形参没有名字（R30） |

- **配置开关：** `enable_r29` 在 `isa.x86` 和（v1.11 起）`isa.neon` 为 `true`；`enable_r30` 只在 `isa.x86` 为 `true`（开 X-C 时关）；rvv、hvx 两者为 `false`；R28 对所有 ISA 开启，不可关。关闭时 R29/R30 完全不运行，R22 照旧（RVV/NEON/HVX 的行为与 v1.8 一致）。
- **QCP 合同库必须使用同样的形参名：** `where` 里的名字就是编译器头文件里的形参名，合同库（如 W10 的 `contracts/avx/`）的参数名要与之完全一致，否则 QCP 找不到参数。
- **处理顺序：** …normalize（R14–R19、R27）→ R28 → R29（x86）→ R21（x86）→ R30（x86，取代 R22）/ R22。每步之后重新解析。
- **R30 相对 R22 的行为变化：** x86 上，控制语句里带向量调用、一条语句里多个向量调用的情形，不再被忽略，而是拒绝。
- **测试：** `rule_tests.py`（载入 `rule_tests_v19.py`）：R28 5 个正例 + 8 个拒绝，R29 3 个正例 + 22 个拒绝，R30 2 个正例 + 10 个拒绝 + 1 个关闭项；旧的 R21/R22 夹具改用旧配置（R29/R30 关）运行，标注"v1.8 behaviour"。变异测试 `regress/mutants19.py`：31 个变异全部被夹具抓住。

### v1.8 新增规则 R27（2026-11-07）

| 规则 | 原形式 | 改写后 | 语义依据 | 拒绝条件 |
|---|---|---|---|---|
| R27（所有 ISA） | 内联汇编语句 `asm`/`__asm__`/`__asm`，可带 `volatile`/`__volatile__`/`__volatile`：模板是空串 `""`，没有输出操作数，没有 clobber，没有 goto 标号，**只有输入操作数**（非空），语句内没有注释；每个操作数表达式无副作用、无 volatile 访问（AST 白名单：变量引用、隐式转换、括号、字面量、成员、下标、C 风格转换、一元 `& - + ~ !`、二元算术/位/比较/逻辑运算；类型含 `volatile` 的子表达式一律不算）。典型来源：XNNPACK `XNN_FORCE_REALIZATION(x)`（`src/xnnpack/common.h:413-426`） | 空语句加注释 `/* R27: empty asm removed */;`。若该语句来自宏展开：宏必须是函数式宏，其 `#define` 行（按使用处的拼写位置读取，所以后续 `#undef`/重定义不影响）的替换体恰好是这一条 asm 语句（可带结尾 `;`，可用反斜杠续行），且被调用的宏就是定义这条 asm 的宏；此时只把这次宏调用（名字到右括号）替换为注释，宏体自带的 `;` 保留为 `;` | 空模板不执行任何指令；没有输出和 clobber，就不改变任何 C 可见状态（寄存器、内存、条件码）；输入操作数只被求值，求值无副作用，所以删除不改变程序的可观察行为。（编译器可能借它阻止优化，那只影响生成代码，不影响 C 语义。）XNNPACK 在非 GNUC 编译器下把同一宏定义为空 | 非空模板（仍按 R14 判断对齐指令，其他 ASM）；有输出、clobber、goto 标号；没有任何操作数（`asm volatile("")`、`asm("" ::)`）；语句内有注释；操作数含副作用（`++`、赋值、调用、解引用 `*`）或 volatile 访问（ASM）；宏体含 asm 以外的语句、对象式宏、由两个宏拼出一条语句、外层宏包着内层宏、宏调用出现在另一个宏的实参里、`#define` 行不符合上述形式（MACRO，与 v1.7 相同） |

R27 在 `normalize` 内（R14 之前）判断。对齐专用 asm 仍走 R14。R27 在 clang AST 上取不到模板、操作数角色和 clobber（`GCCAsmStmt` 的 JSON 里只有操作数表达式），所以语句形态在拼写文本上检查，操作数在 AST 上检查。

### v1.7 新增规则与 `--isa hvx`（2026-11-07）

| 规则 | 原形式 | 改写后 | 语义依据 | 拒绝条件 |
|---|---|---|---|---|
| R25（所有 ISA，只在给出 `--entry F` 时运行） | 主文件里定义的、不在 F 调用图内的函数 | 删除其定义和原型声明。**保留**：F；带 constructor、destructor、used、retain、weak、weakref、alias、ifunc、asm 标签属性的函数；在"调用"之外被引用的函数（取地址、存入函数指针、各种初始化器；引用来自任何函数体，含本身会被删的死函数，以及非函数的顶层声明；`alias`、`cleanup` 属性指名的函数也算）；以上各函数的被调函数，传递闭包。`normalization.json`/`lowering.json` 的 `r25_retained` 逐个记录保留原因 | 不可达、无特殊属性、地址未被取的函数不会被执行，删除不改变 F 的行为。对"死函数里取地址"保守地保留，因此可能多留，不会多删。头文件中的函数不动。QCP 2.1.4 不接受带按值向量形参的死函数（例如 XNNPACK 生成文件里未用的辅助函数） | F 在输入文件中没有定义（R25）；要删的函数位于宏展开之内（MACRO）。没有 `--entry` 时 R25 完全不运行 |
| R26（`--isa hvx`） | `*(T*)&v`，`v` 是局部（自动存储）、非 volatile 的向量变量；`T`（脱糖后）是字符类（`char`、`signed char`、`unsigned char`，所以 `int8_t`、`uint8_t` 可用）或该向量的元素类型（含其有无符号变体），且 `T` 的拼写是单个标识符（`unsigned char` 这类带空格的拼写目前拒绝，用 typedef 名）；偏移为 0；整个表达式只作为右值读取 | `qcp_p_lane0_<类>_<拼写>(&v)`，在 `qcp_hvx_ptr_ops.h` 里定义为对 `v` 首字节的 `memcpy` 读取 | C11 6.5p7：经字符类型读对象表示总是允许；经元素类型读，是对向量 lane 0 的读取，与 HVX 向量在内存中的 lane 布局一致。偏移 0 即 lane 0（小端）。操作名带向量类，避免不同向量类之间的名称冲突 | 全局/静态/volatile 的 `v`；`v` 不是变量；`T` 不是字符类也不是元素类型（长元素向量上的 `int32_t` 等）；`T` 的拼写含空格（`signed char`）；数组形式 `((T*)&v)[0]`、经中间指针变量；写、复合赋值、自增、对结果取址；偏移不为 0。除 R26 站点外，对向量变量取地址一律拒绝（ADDROF），向量形参、静态向量照旧拒绝（VECPARAM、STATIC） |

`--isa hvx`：解析标志 `-target hexagon-linux-musl -mcpu=hexagonv67 -mhvx=v68 -mhvx-length=128B`（与 W03 使用的 `zig cc` 目标等价，直接调 clang），规则 R1–R8、R11、R15、R16、R23、R25、R26 与 RVV 相同的方式作用于 `HVX_Vector`、`HVX_UVector`、`HVX_VectorPair`、`HVX_VectorPred`。R22 对 hvx 不运行。R21 对 hvx 关闭（`enable_r21: false`）。输出 `<stem>.lowered.c`（首行 `#include "qcp_hvx_ptr_ops.h"`）、`qcp_hvx_ptr_ops.h`、`qcp_hvx_ptr_ops.proto.h`、`<stem>.normalized.c`、`<stem>.lowering.json`。

- **向量类型的规范化。** AST 把 `HVX_Vector` 等写成宏展开出的 `HEXAGON_Vect1024`（长元素，32 lane，pair 为 64 lane），内建与 `xnn_hvx_vector_t` 是 int 元素向量。`vector_canonical` 把两类都映射到 `HVX_Vector`/`HVX_VectorPair`，保证同一操作只生成一份。
- **Q6 宏**只接受平凡转发宏 `Q6_X(P..) -> __builtin_HEXAGON_V6_name_128B(P..)`，用 `clang -E -dM` 机械检查；其他形式拒绝。
- **XNNPACK 头文件里的 `xnn_*` wrapper**（`xnn_loadu_s8`、`xnn_max_s8`、`xnn_reduce_max_s8`、`xnn_set1_s8`、`xnn_vadd_f32` 等）按操作处理（`kind: "wrapper"`，生成 `qcp_p_xnn_*`），**不内联**（内联需要 F1–F3，暂缓）。wrapper 函数体不由本工具降低；证明时要么按"平凡转发 wrapper"进合同库，要么需要 F1–F3 后证明函数体。
- **向量 load**（`*(HVX_UVector*)p`）生成 `qcp_p_load_<向量类>_<元素类型>`；指针的指向类型必须是字符类或 `void`，否则拒绝（VECEXPR）。
- **向量 store（v1.11 R37）**：`*((VT *)p) = v;` 生成 `qcp_p_store_<向量类>_<元素类型>(p, &v)`，条件见 v1.11 一节。
- 尚未实现：F1–F3、P4、H7（XNN-004 的修复变体 V-007）。因此 `xnn_reduce_max_s8` 保留其 `float` 返回，lane-0 的 `*(int8_t*)&v` 若在头文件 wrapper 内就不在本工具处理范围。
- **`--preprocessed` + hvx**：解析并运行 R25，但 wrapper 函数体（含 R26 之外的构造）会被拒绝，直到 F1–F3 完成；s8-rmax 的预处理单元得到 5 条拒绝（见 REPORT）。

## x86（`--isa x86`）

做规范化（R14–R22、R27–R30）和 v1.10 的 X-C 向量出参化（R24、R31、R32，见下节；开启时代替 R22/R30）。解析配置在 `config.json` 的 `isa.x86`：目标 `x86_64-unknown-linux-musl -mavx`，profile 带 `immintrin.h` 和 `src/xnnpack/common.h` 等，`user_includes` 覆盖 XNNPACK 的 `simd/f32-avx*.h`。`<pthreadpool.h>` 在部分工作副本里缺子模块，所以 `@tool/stub-include/pthreadpool.h`（只含 `typedef struct pthreadpool* pthreadpool_t;`）作为**最后一个**包含路径：真头文件存在时用真的，缺失时才用桩；桩用于解析，以及在真头文件缺失时编译差分测试 harness（`validate*.py`；原版和改写版看到同一个桩，kernel 只用到 `pthreadpool_t` 类型，不调用 pthreadpool）。输出为 `<stem>.normalized.c` 和 `<stem>.normalization.json`（与 `--isa neon` 相同；没有 `lowering.json`）。

`--preprocessed`：输入是自包含的预处理单元（`gcc -E -P -CC -nostdinc`，shim 头文件已内联），单独解析（无系统头路径、无前置包含），并启用 R20。W02 的 `vabs-avx` 单元上 R20 删除的函数数量、R21/R22 触发次数见 `REPORT.md`。`normalization.json` 里的 `r20_retained` 列出所有保留的 `static inline` 函数及原因。

QCP 证明用的 shim（如 `qcp_mm256_storeu_ps(float*, const __m256*)` 加宏 `_mm256_storeu_ps(p,a) → qcp_mm256_storeu_ps((p), &(a))`）在预处理阶段展开，不属于本工具。

QCP 支持 do-while 本身，但循环不变量要写在循环体之后、`while` 之前（`do { ... } /*@ Inv Assert ... */ while (c);`，见 QCP tutorial T3-6），所以不需要像旧项目那样手工改成 while。

R6 的安全条件（check_lifts）：

- (a) 被提升的调用没有副作用。它们只能是纯运算或 load；store 返回 void，不会被嵌套。
- (b) 语句其余部分只写具名变量（`++`、`--`、`=`、`op=`）。语句自身的顶层赋值或初始化除外，C 本来就把它排在操作数求值之后。
- (c) 被提升的调用不读取其余部分写入的任何变量。

三条都满足时，提前求值不可观测。

**拒绝的情形：**
- 循环条件、增量或 for-init 中有向量调用；
- `&&`、`||`、`?:`、逗号的非首操作数中有向量调用；
- 不满足 R6 安全条件；
- 函数有向量类型的参数或返回值；
- 非 intrinsic 函数接受向量；
- 其他种类的向量表达式；
- 需要改写的部分位于头文件宏展开之内。

### v1.10：X-C（x86 向量出参化，含 R24；2026-11-07）

动机：x86 的"按值结构体向量 + `where`"形式让 QCP 符号执行超线性变慢（W10 vsigmoid 的 u16 kernel、W07、W02、W06 的数据：W06 跑了 3.5 小时、57 GB 后被杀）。RVV 的指针化形式没有这个问题，所以 x86 也改成出参形式。配置项 `enable_xc`（`isa.x86` 下默认 true，其他 ISA 不得开启，强行打开会被拒绝 `X-C`）；开启时 R30、R22 不再运行（`enable_r30` 必须为 false）。RVV/NEON/HVX 的输出与 v1.9 逐字节相同（版本字符串除外）。顺序：R29（先提升嵌套调用）之后做 X-C。

| 规则 | 原形式 | 改写后 | 拒绝条件 |
|---|---|---|---|
| R31 | `T v = f(a, b, imm);` | `T v; qcpo_f(&v, &a, &b, imm);` | 见下 |
| R31 | `v = f(..);`，v 不在调用的参数里 | `qcpo_f(&v, ..);` | |
| R31 | `v = f(..);`，v 是调用的操作数 | `{ T qcpv_tN; qcpo_f(&qcpv_tN, ..); qcp_copy_T(&v, &qcpv_tN); }` | |
| R31 | 非向量结果的调用（store、extract、movemask），向量参数是变量 | 同一表达式，向量实参改为 `&v`，名字改为 `qcpo_*` | |
| R32 | `T d = s;` / `d = s;` | `T d; qcp_copy_T(&d, &s);` / `qcp_copy_T(&d, &s);` | 自赋值；两侧向量类不同 |
| R24 | 单元内定义的 `static` 函数 `T g(T x, ..)` | `void g(T *qcp_r, const T *qcpp_x, ..)`；函数体里 `x` → `(*qcpp_x)`（v1.12.1 起，函数体写了或取了地址的形参改为函数体开头的局部拷贝 `T x; qcp_copy_T(&x, qcpp_x);`，见 G-R24w）；`return e;` → `{ <e 写入 *qcp_r>; return; }`；调用处实参 `&var` | 非 static；返回类型带限定；调用处向量实参不是变量；标量实参提到向量形参；被写形参的写入方式本身不被支持（`v += w` 等向量表达式，R31） |

`qcpo_*` 的名字、每个形参的角色（`out`/`vec-in`/`scalar`）和结果种类记录在 `<k>.lowering.json` 的 `xc.ops`（含来源：函数式宏、仅声明、系统头文件、用户头文件）。`qcp_x86_ptr_ops.h` 在宿主上把每个 `qcpo_*`、`qcp_copy_T` 定义成对原 intrinsic 的直接调用（用于编译和差分，`-DQCP_XC_ALIASCHECK` 时遇到输出与输入别名的存储会 abort，用来检查临时变量确实被插入）；`qcp_x86_ptr_ops.proto.h` 只有原型。合同库另行提供合同。`--lowered-input` 用于对本工具自己的输出再运行一遍（幂等性检查）：此时容忍未声明的 `qcpo_*`/`qcp_copy_*`，并允许 in-unit 函数收到 `&vec` 实参。

**其他拒绝条件**（每条都有拒绝夹具，并且有"关掉该条件就失败"的变异体）：

- 向量调用在 `if`/`while`/`for`/`switch` 的条件或头部、或这些语句的无花括号主体里；
- 向量调用在 `?:`、`&&`、`||`、逗号、`sizeof` 之下；
- 向量变量的地址被取（`&v` 只在上述生成形式里出现）；
- 向量类型的表达式不是调用或变量（`?:`、GCC 向量运算符、向量强转、初始化列表、对向量指针解引用等）；
- 向量声明与其他声明符并列、声明在 `for` 初始化里、文件作用域的向量变量、含向量字段的 record；
- 向量调用的结果被丢弃；
- 纯度和语句位置的条件沿用 R29；宏 intrinsic 在展开后处理，函数式宏嵌套宏 intrinsic 参数的情形拒绝，不静默跳过。

**语义依据：**

1. `T v = f(a)` 与"把 `f(a)` 写进 `v` 的存储"等价：`v` 是新声明的局部，只有这一条初始化。
2. intrinsic 是纯函数；出参形式的合同（Ensure）逐 lane 与按值形式相同，`qcpo_f` 仅把结果放在 `*qcp_r`。
3. `v = f(.., v, ..)` 若直接写成 `qcpo_f(&v, .., &v, ..)`，输出与输入别名，读写顺序不再由合同保证；所以插入临时变量，再复制，保持"先读后写"。这个情形有专门夹具，宿主的 `QCP_XC_ALIASCHECK` 能发现缺了临时变量。
4. 按值形参是调用者实参的只读副本；改成 `const T *` 不改变被调函数能观察到的值（形参不被写、不被取地址，由拒绝条件保证；调用处实参必须是变量，所以不会指向会被被调函数改动的存储：调用期间调用者不运行）。
5. 复制 `d = s` 与 `qcp_copy_T(&d, &s)` 同义（合同：逐 lane 复制，源不变）。

**已知问题：** `--preprocessed` 输入（shim 已内联、intrinsic 在单元内以外部链接定义）会被 R31 拒绝，因为单元内定义了与 intrinsic 同名的函数；这是决策项（见 REPORT），候选规则是在调用被重定向后丢弃单元内的 intrinsic 词汇表定义。

### v1.12：X-C 扩展到 NEON，R38（2026-11-07）

版本串 `rvv_ptr_lower 1.12.0`。基线是 v1.11；默认配置下 RVV、x86 的输出与 v1.11 逐字节相同（只有版本串不同）；NEON 的 `heap_write_regex`、`pure_extra` 改动不改变 40 个 NEON kernel 的默认输出（见 REPORT 的回归记录）。

动机：QCP 缺陷 B1——被调函数有按值结构体形参、调用处用 `where v=&x` 时，Require 的原子没有被消耗，VC 左端自相矛盾。NEON 用 shim 单元（`float32x4_t` 是带 `s0..s3` 字段的 struct）时同样会遇到，所以把 x86 在 v1.10 证明可行的 X-C（R24/R31/R32）原样加到 NEON，由 ISA 开关控制。

- **X-C 对 NEON 可用**（`enable_xc: true`，同时需要 `enable_r21: true`，因为 `args_text` 拒绝同一个向量变量作两次实参；`enable_r29` 默认已开）。默认关闭；随工具提供 `config-neon-xc.json`（只比 `config.json` 多这两项）。`--isa hvx` 的 `enable_xc` 仍被拒绝（见下）。
- **向量类型**：`vector_type_regex` 对类型拼写和脱糖拼写都匹配（旧行为），所以 `typedef float32x4_t xnn_simd_f32_t` 的 `xnn_simd_f32_t` 自动算向量，不需要新的正则。
- **输出文件**：`qcp_neon_ptr_ops.h`（宿主头，`#include <arm_neon.h>`）和 `qcp_neon_ptr_ops.proto.h`；x86 的仍是 `qcp_x86_ptr_ops*.h`。
- **指针形式豁免（`xc_ptrform`，NEON 开）**：声明但没有函数体的被调函数，名字匹配 `heap_write_regex`（NEON 现为 `^(?:(?:qcp_)?vst|(?:memcpy|memmove|memset)$)`，加了 `qcp_vst*`），形参是 `const V *`（V 为向量类型），则实参 `&var`（var 是普通向量变量或形参）既不算逃逸地址也不算按值使用——被调函数没有函数体，指向的又是 const，所以这是一次只读传递。其余取地址仍按 R31 拒绝：名字不在白名单、形参不是 `const V *`、被调函数在单元内有定义、地址存进指针变量、传给纯 intrinsic 原型。
- **R38（X-C 末尾）**：声明但没有函数体、名字匹配 `pure_regex` 或 `heap_write_regex`、签名里有按值向量、且 X-C 之后单元内没有其他声明引用它的原型，连同夹在声明符与 `;` 之间的 `/*@ ... */` 合同注释一起删除（它们的调用已被改成出参操作，按值原型和按值合同是死文本）。仍被引用的、或名字不在词汇表里的按值原型保留，由 `xc_postcheck` 拒绝（不静默丢弃）。x86 的 X-C 也经过 R38，现有输出不变（R33 已经删除了 x86 的 wrapper 定义，且 x86 单元里没有这类原型）。
- **`pure_extra`（配置项，按 ISA）**：声明但没有函数体、不匹配 `pure_regex` 的被调函数名列表，`call_kind` 把它们当纯函数。NEON 配 `["__assert_fail"]`：`assert` 展开出的 `__assert_fail` 不写程序可观察的内存、只终止程序，把含 `assert` 的 xnn simd wrapper 视为纯函数，嵌套调用才能被 R29 提升。依据同监督者队列 G1，这里只对 NEON 打开（x86 的 G1 仍留给 v1.13，W15 的 AVX 单元仍会遇到它）。
- **HVX 没有 X-C**：HVX 走 `Lowerer` 路径（`qcp_p_*` 指针操作），xnn_* 头文件 wrapper 已经是指针形式，kernel 里不出现按值向量的单元内函数时 B1 不会出现；单元内按值 `HVX_Vector` 形参的辅助函数（如 qs8-qc8w-gemm 的 `rescale_fp32`）仍由 `VECPARAM` 拒绝。把 X-C 接进 HVX 需要把 `Lowerer` 与 X-C 的 ops 记录合并，留给后续版本（见 REPORT 决策项）。

测试：`rule_tests_v112.py`（NEON X-C 正例含宿主 gcc 差分、R38、指针形式豁免的拒绝夹具、`pure_extra`、默认关闭）；`rule_tests_v110.py` 里"X-C 只支持 x86"的拒绝夹具改成 hvx。变异测试 `regress/mutants112*.py`（在 v1.11 的 52 个之上加 11 个）。

### v1.18：R51（2026-11-11）

版本串 `rvv_ptr_lower 1.18.0`。基线是我的 v1.17 工作副本（仓库里目前是 v1.15）。需求来自 E1 的 Codex worker（`c03-gemm-igemm/work/REQUEST-TOOL.md`）：f32-gemm 的 RVV Bopt 里有 `while (__builtin_expect(nc >= 16, 1) != 0)`（共 32 处调用，另有一处在注释里），QCP 报 `Use of undeclared identifier __builtin_expect`（声明了原型也报 `Cannot find the function spec name anonymous for function __builtin_expect`）。

- **改写：** `__builtin_expect(e, c)` → `(e)`，`__builtin_expect_with_probability(e, c, p)` → `(e)`。参数列表用括号配对切分，`e` 的文本逐字复制。
- **语义依据：** GCC 手册：`__builtin_expect(exp, c)` 的返回值就是 `exp`，`c` 只是给编译器的分支提示，不影响值。`e` 只在 `(e)` 里出现一次，求值次数不变。
- **类型：** 调用把 `e` 转成 `long` 再返回 `long`，而 `(e)` 的类型是 `e` 的类型。所以只在两者行为一致的位置改写：调用是条件（if/while/do/for/`?:`）、`!`/`&&`/`||` 的操作数，或与整数字面量做 `==`/`!=` 比较；并且 `e` 是整数、bool 或指针类型（转 `long` 不改变"是否为零"，也不改变与小字面量的比较结果）。浮点的 `e`（转 `long` 会截断）和算术里的值（`long` 与 `int` 的运算宽度不同）一律拒绝，不泛化。
- **内建的确认：** 工具要求被调的 `FunctionDecl` 是 clang 为内建函数生成的隐式声明（AST 里 `isImplicit`）。程序里即使写了兼容的原型 `long __builtin_expect(long, long);`，被调用的就是用户声明，拒绝；clang 不允许程序定义同名函数（解析错误）。
- **宏：** 写在主文件文本里的调用才改。头文件宏（`XNN_LIKELY(x)` 展开成 `__builtin_expect(!!(x), 1)`）在未预处理的源码里不是主文件的文本，不处理（没有变化，也不拒绝）；预处理单元里宏已展开，调用是主文件文本，会被改写。
- **验证：** E1 的探针形态 `return __builtin_expect(nc >= 16, 1) != 0;`（带规格）：v1.17 输出 QCP rc=1（undeclared identifier），v1.18 输出 `return (nc >= 16) != 0;` QCP rc=0（符号执行成功）。真实的 f32-gemm Bopt 与 Bopt_fixed 经 `--isa rvv`：v1.17 的输出里 33 处，v1.18 只剩注释里的一处，其余差异只是这些调用（见 REPORT 第 16 轮）。
- **开关：** 配置项 `enable_r51`（缺省开，不改任何 config 文件，sha256 不变）。

测试：`rule_tests_v118.py`（R51 正例在 neon/x86/rvv 配置下各一个：if/while/do/for、`?:`、`!`、`&&`、`== 1`、`!= 0`、`0 == …`，整数/bool/char/unsigned long long/指针的 `e`，几种常量提示（枚举常量、`1 + 0`、`sizeof` 表达式），`e` 有副作用（`bump()`）仍只求值一次，宏展开的调用不动，原程序与改写后的程序在宿主 gcc `-O0/-O2` 下输出相同；开关关闭的对照；拒绝 00–09：用户声明的同名函数、提示不是常量、用在算术里、作实参、作返回值、浮点 `e`、调用嵌套、与非字面量比较、with_probability 的提示不是常量、与字面量比较但经过加法；"不处理"：其他内建、名字相近的函数、宏里的调用）。变异：`regress/mutants118.py`（12 个，每个指定非空的"必须失败"夹具列表）。

### v1.17：R49（2026-11-11）

版本串 `rvv_ptr_lower 1.17.0`。基线是我的 v1.16 工作副本（仓库里目前是 v1.15）。需求来自 E1 的 Codex worker（`c03-gemm-igemm/work/REQUEST-TOOL.md`）：f32-igemm（及 qd8-f32-qc8w-igemm）NEON 原版 A 回退 indirection 表时有 `a = (const float**restrict) ((uintptr_t) a - ks);`，QCP 2.1.4 对 cast 类型名里的 `restrict` 报 `Syntax error: unexpected token 'restrict'; expected ')'`（最小复现 `runs/phase2d-restrict-cast01/restrict.c`）。QCP 对 `__restrict`、`__restrict__` 同样报错（`scratch/spell117.sh`，`v117/spell/`）。

- **改写：** 只删除显式 cast 的类型名里的 `restrict` 限定（各层指针上的都删）。工具找到 cast 的 `(`（AST 里 `CStyleCastExpr` 的起点，宏体里的 cast 取它在主文件里的书写位置），按括号配对找到类型名的结尾，扫描其中的记号（跳过注释），删除 `restrict` 记号和它后面的空白（若它是类型名里最后一个记号，连同前面的空白一起去掉）。类型名之外的文本一字不动。
- **语义依据：** C11 6.5.4p5：cast 的结果不是左值；6.3.2.1p2 的左值转换使右值失去限定，所以 cast 表达式的类型是被命名类型的无限定版本；6.7.3p8：`restrict` 的含义只涉及"通过该受限指针类型的左值访问的对象"。cast 的结果从来不是这样的左值，所以删掉类型名里的 `restrict` 不改变程序行为。函数指针类型的形参里的限定符按 6.7.6.3p15 在类型兼容性里被忽略，同样不改变行为。
- **不做的事：** 形参、局部变量声明、typedef、结构成员里的 `restrict` 都保留（QCP 接受这些位置）；复合字面量 `(int *restrict){…}` 的类型名不是 cast，不改；`sizeof(int *restrict)` 不改；经 typedef（`typedef int *restrict rp; (rp) x`）或展开成限定符的宏带进来的 restrict 不在 cast 的文本里，不改。不会推广成"删除所有 restrict"。
- **自检：** 改写后重新解析，所有显式 cast 的类型（去掉 `restrict` 和空白）与改写前逐项相同，否则以 INTERNAL 拒绝。clang 的 AST 里 cast 类型本身已经不带 restrict（右值），所以这个检查只证明 const/volatile/指针层数没有被碰；"只删了 restrict 记号"由夹具的精确文本断言和变异保证。
- **和 R19 的关系：** R19（规范化阶段）把 `__restrict`/`__restrict__` 改成 `restrict`。R49 在 R19 之前运行，也认这三种拼写，所以 cast 里的 GNU 拼写在 R19 看到之前就被删掉了（否则 R19 会把它们变成 `restrict` 再留在 cast 里）；声明里的 GNU 拼写照旧由 R19 改成 `restrict` 并保留。
- **QCP 验证：** 最小复现 `restrict.c`：v1.16 输出 QCP rc=1（`unexpected token 'restrict'`），v1.17 输出 rc=0；E1 c03 的真实 f32-igemm X-C 单元（`unit.i`，`--isa neon --preprocessed --config config-neon-xc.json`）：v1.16 输出 rc=1，v1.17 输出 rc=0，两份输出只差这一行（见 REPORT 第 15 轮）。
- **对其他 kernel 的影响：** 回归里只有含 restrict cast 的文件变（NEON 的 f32-igemm-minmax 与 qd8-f32-qc8w-igemm-minmax），变化只是 cast 里的 `restrict` 记号（`compare117.py` 逐行核对），其余逐字节相同。
- **开关：** 配置项 `enable_r49`（缺省开，不改任何 config 文件，sha256 不变）。

测试：`rule_tests_v117.py`（R49 正例在 neon/x86/rvv 配置下各一个：紧凑与带空格的写法、两层 restrict、与 const/volatile 并存、指向数组的指针类型、嵌套 cast、函数指针类型的 restrict 形参、for 头里的 cast、文件作用域初始化式里的 cast、宏体里的 cast（只改一次）、注释里的 `restrict` 保留、两种 GNU 拼写，原程序与改写后的程序在宿主 gcc `-O0/-O2` 下输出相同；"不处理"：typedef、结构成员、形参（含 `a[restrict]`）、局部和文件作用域声明、`sizeof`、复合字面量、typedef 带进来的 restrict、字符串、注释、标识符 `restricted`；开关关闭的对照；没有 restrict 的 cast 不动）。变异：`regress/mutants117.py`（12 个，每个指定非空的"必须失败"夹具列表）。

### v1.16：R48（2026-11-11）

版本串 `rvv_ptr_lower 1.16.0`。基线是仓库里的 v1.15（与我的 v1.15 工作副本逐字节相同，sha256 `93fa15c9...edaf7`）。需求来自 E1 的 Codex worker（`c05-maxpool/work/REQUEST-RULE.md`）：f32-maxpool 和 f32-argmaxpool 的 NEON 原版 A 被 R23 拒绝在 `const float* i1 = 1 < kernel_elements ? *i++ : i0;`（"the dereference is nested in a ConditionalOperator"）。R23/R23b 故意拒绝条件分支里的副作用，所以这条规则只为这一种受限形态存在。

- **改写：** `T *r = cond ? *cur++ : fb;` → `T *r;` + 换行 + `if (cond) { r = *cur; cur += 1; } else { r = fb; }`。声明的作用域和类型不变；声明头（类型和名字）逐字保留，`cond` 与 `fb` 逐字复制。工具先跑 R48，所以随后 R23 看到的是普通的 `*cur`（R23 对 `T v = *p++;` 的形态照旧处理，不受影响）。
- **等价依据：** C11 6.5.15p4：条件运算符先求第一个操作数，之后有一个顺序点，然后恰好求值另外两个操作数之一，另一个不求值；C11 6.5.2.4p2：后置 `cur++` 的值是 `cur` 的旧值，副作用在完整表达式结束之前完成。因此原语句里 `cond` 恰好求值一次；只有真分支读取 `cur` 的旧值并让 `cur` 加一；假分支既不读 `cur`，也不推进它。改写后的 `if (cond)` 同样只求值一次 `cond`，真分支读 `*cur`（旧值）再加一，假分支只求值 `fb`。整条语句里 `cur` 只出现这一次（`count_refs == 1`），而且 `cond`/`fb` 无副作用、不提到目标变量，所以读取和推进在真分支内的先后次序是不可观察的。两个分支都在下一条原语句之前给目标变量赋了值，声明与赋值分开不改变作用域内任何后续读取看到的值。**不会无条件推进，也不会预读。**
- **顶层 const：** `T *const r = ...` 不能拆成声明加赋值而不丢掉 const，改写后的形式不是合法 C，所以工具**拒绝**（`const float* const i1 = ...` 之类）。指向 const 的指针（`const float* i1`）允许，指针变量本身必须可赋值。
- **QCP：** 改写后的单元 QCP 2.1.4 能解析（maxpool/argmaxpool 的 X-C 单元，`v116/qcp-parse/`）；带规格的小函数（含真/假两条分支的读取）符号执行成功（`v116/qcp-sym/`，规格里用 `data_at(input, float *, a)` 单元格；QCP 对 `PtrArray::full` 的 `*i` 读取需要库里的 strategies，与本规则无关）。
- **只改一种形态：** 其他位置的 `c ? *p++ : q`（赋值、返回、实参、嵌套）不是 R48 的候选，仍然由 R23 拒绝；候选是"声明里初始化式的根是 `?:`，且某个分支里有 `*p++`/`*++p`/`*p--`/`*--p` 形态"的语句，候选不满足形态就报 R48 拒绝并写明原因（所以 v1.15 里被 R23 以别的原因拒绝的这类声明，现在原因变成 R48 的具体条件）。
- **对其他 kernel 的影响：** 回归（RVV 35 + NEON 40、x86 六组、HVX 五组、前几轮解锁的十个单元）里只有 NEON 的 f32-maxpool 与 f32-argmaxpool 变了（原来被拒绝，现在 0 拒绝），其余逐字节相同（见 REPORT 第 14 轮）。
- **开关：** 配置项 `enable_r48`（缺省开，不改任何 config 文件，sha256 不变）。

测试：`rule_tests_v116.py`（R48 正例：`i0 = *i++` 加两个三目的程序，在 neon/x86/rvv 配置下与原程序对跑并核对期望输出，表格尾部紧接 PROT_NONE 页，假分支若读取就会崩溃；循环体与嵌套块里的第二个程序（`&&`/`||`/`!` 条件、紧凑写法、非 const 目标）；开关关闭时仍被 R23 拒绝；拒绝 00–25：volatile 游标、取址、游标重复（假分支、条件）、条件有副作用、条件里的函数指针调用、宏、多声明符、顶层 const、顶层 restrict、存储类、假分支自增、嵌套三目、前置自增、形参游标、static 游标、全局游标、for 头里的声明、非指针目标、假分支提到目标、条件提到函数、条件提到 volatile、注释夹在分支之间、声明头里的注释、条件里的赋值、`*i--`、成员游标 `*c.p++`；"不处理"：没有 `*p++` 的三目、赋值形式、非指针目标 `int v = c ? *p++ : 0;`、带属性的声明（后三者仍由 R23 按原样拒绝））。变异：`regress/mutants116.py`（30 个，每个指定非空的"必须失败"夹具列表；互相冗余的检查一并去掉；沿用 INCOMPLETE 检查）。

### v1.15：R47（2026-11-09）

版本串 `rvv_ptr_lower 1.15.0`。基线是仓库里的 v1.14（与我的 v1.14 工作副本逐字节相同，sha256 `6c77a19e...fedd3`）。依据是 W26 的 G-T6：真实 NEON 单元尾部 `v_3` 未初始化却被 `vqtbl4q_u8` 读取，QCP 在 `qcpo_vqtbl4q_u8` 处报 "Cannot derive the precondition"。

- **这条规则不是等价改写，是建模假设。** 它把"读取不确定值"建模为"取某个任意值"。C11 6.2.6.1p5 与 6.7.9p10 下，自动存储期、未初始化的对象有不确定值；对没有陷阱表示的类型（`unsigned char` 等），读取得到某个合法值。但 C11 6.3.2.1p2 另说：如果一个自动存储期的对象可以声明为 `register`（地址从未被取过）且未初始化，读取它的行为未定义。向量局部变量在这条规则的适用范围内（地址不被取）恰好是这种对象，所以**严格按 6.3.2.1p2，源程序的这个读取可能是 UB**；R47 的改写假设"实现给出某个值"，这对 XNNPACK 的 tbl128 NEON 单元（`v.val[3]` 从未赋值，XNNPACK 原样如此）是 W26 证明所需要的模型（W26 报告其引理对任意 T3 成立，被存储的字与 T3 无关），不是 C 标准保证的。使用这条规则得到的证明，结论的前提里含有这个假设，应记入 ledger 的"建模假设"一栏。
- **触发条件：** 向量局部变量（`is_vec`）、声明是块的直接子语句、单个声明符、没有初始化式、不是 `static/extern/thread_local`；变量的所有引用按求值顺序排列（赋值的右侧先于左侧，所以 `u = f(u)` 第一次出现是读），排在最前的引用是读取（左值到右值转换）。排在最前的引用是写入（`v = ...`）或没有引用的变量不处理、不拒绝，与 v1.14 行为相同。
- **拒绝条件（判断不清一律拒绝，原因写进 rejection）：** 候选变量的任一引用是取地址、`sizeof`、成员访问或其他不是"整体读取/整体赋值"的用法；第一次读取在宏体里或别的文件里；第一次读取所在的语句不是块的直接子语句（在 `if`、循环、`switch`、嵌套块里：别的路径上可能先有写入，或循环的后一轮会看到写入）；读取经过 `?:`、`&&`、`||`、逗号、强制转换、其他运算符；元素类型无法由 C 类型确定；`qcpo_vindet_*` 名字已被用作标识符。
- **已知限制：** R47 不做"明确赋值"分析。第一次出现是条件写入、之后又有读取的变量（`T v; if (c) v = ...; use(v);`）不是 R47 变量，保持原样；读取在循环里的变量（第一次出现是读取）被拒绝。这些情形下 QCP 仍会在读取处失败，不会被悄悄接受。
- **元素类型与合同表：** NEON 由类型名得到（`uint8x16_t` → `u8x16`，`int32x4_t` → `s32x4`，`float32x4_t` → `f32x4`，`float64x2_t` → `f64x2`）；x86 只有浮点寄存器（`__m128`/`__m256`/`__m512` → `f32x4/8/16`，`__m128d`/`__m256d`/`__m512d` → `f64x2/4/8`），整数寄存器 `__m128i/__m256i/__m512i` 的 C 类型不含 lane 类型，**拒绝**。数组族：`u8`→`UChar`，`s8`→`Char`，`u16`→`UShort`，`s16`→`Short`，`u32`→`UInt`，`s32`→`Int`，`u64`→`UInt64`，`s64`→`Int64`；浮点按比特 lane（QCP-001）：`f32`→`UInt`，`f64`→`UInt64`。合同文本是 `Require <族>Array::undef_full(qcp_r->s, N)`、`Ensure exists (V : list Z), Zlength(V) == N && <族>Array::full(qcp_r@pre->s, N, V)`。
- **工具产出什么：** 重写事件 `rule: R47`（`original` 为空，`rewritten` 是 `\n<缩进>qcpo_vindet_<T>(&v);`）；`qcp_<isa>_ptr_ops.h` 里 `#define qcpo_vindet_<T>(r) ((void)(r))`（宿主实现不改对象，与原程序读取同一份垃圾值）；`qcp_<isa>_ptr_ops.proto.h` 里该函数的原型和合同注释；`lowering.json` 的 `xc.vindet` 列表（名字、向量类型、lane 数、数组族、Require、Ensure、站点数；没有 R47 事件时没有这个键，所以与 v1.14 的输出相比其他文件不变）。**合同库不由工具维护**：工具只给出合同文本，进入各 ISA 的共享合同库（逐字节审阅、记 sha256）是库维护者的事。
- **与 `--lowered-input` 的关系：** 工具输出里的 `qcpo_vindet_*(&v);` 是 `&v` 形式，第一次出现不是读取，所以再跑一遍不处理（幂等，由夹具框架的第二遍检查覆盖）。
- **开关：** 配置项 `enable_r47`（每个 ISA 的块里，缺省开；只在 `enable_xc` 开时有意义）。没有改 `config.json` 和 `config-neon-xc.json`（sha256 不变）。

测试：`rule_tests_v115.py`（R47 正例：NEON 含宿主 gcc `-O0` 对照、`u = f(u)`、四个 x86 浮点寄存器含宿主 AVX2 对照；"不处理"：写入在先（含条件写入的已知限制）、标量、带初始化式的变量；关闭开关；拒绝 00–10）。变异：`regress/mutants115.py`（22 个，每个指定非空的"必须失败"夹具列表；互相冗余的检查一并去掉；沿用 v1.14 的完整性检查，输出里没有 "N/M cases as expected" 行就标 INCOMPLETE）。全集 406/406（v1.14 的 388 + R47 的 18）。一个 v1.14 夹具的期望随 R47 变了：`R44 positive (neon, X-C on, neon-xc config)` 的源码里外层 tuple 的 `val[3]` 从未赋值，R44 之后的 `v_3` 现在恰好得到一次 `qcpo_vindet_u8x16(&v_3);`（夹具断言恰好一次、位置在声明之后，宿主侧补一个空函数）。

### v1.14：R43、R44、R45、R46（2026-11-09）

版本串 `rvv_ptr_lower 1.14.0`。基线是 v1.13（我的版本）。HVX X-C 不在本版范围，留给 v1.15。规则行见规则表。

- **R46 的合约：** 宏嵌套的定位只在名称解析成功、且"次序超出"或"区间校验失败"时记原因（"function-like macro X nested in the arguments of macro Y: its expansion could not be located"）；名字解析不出来、不是已知宏、没有外层宏时保持沉默，因为宏体里的宏节点也会走同一条路径（回归夹具：NEON R29 positive 里的 `vmlal_lane_s16` 体内宏）。R46 现在对所有 ISA 生效（R29 在 x86 和 NEON 开着），所以 v1.13 里期望"拒绝"的四个夹具（R29 neon 10、R29 not applied neon、R30 07、X-C 26）改成期望提升，夹具名后缀写明。
- **R45 与 R17 的分工：** float/double 的函数内 static 数组归 R45，其他元素类型仍归 R17；R17 的 x86 正对照夹具改用 `enable_r45 = false` 的配置，原有覆盖保留。R45 的结果名是 `qcp_<函数>_<名字>`（W09 的 R33 stand-in 用的是 `qcp_table`、非 static），见 REPORT 第 12 轮的对照。
- **R43 与 R28 同一阶段：** 同一遍访问，同一套位置去重，十六进制浮点仍由 R28 给出十进制展开并校验位型。R43 的 token 值和类型不变，所以不需要位型校验。
- **R44 的候选条件：** 只处理未初始化的 tuple 局部变量，并且该变量必须整体作为实参传给一个在主文件里有原型（无函数体）的查表 intrinsic（`passed_to_lookup`）。不满足的变量一律不碰、不拒绝、不记事件：真实 `arm_neon.h` 的源文件里的 tuple 局部变量（例如 x32-packw-gemm-goi 里从不传给查表的 `uint32x4x2_t`）保持原样，由其他规则或 X-C 处理；回归（packw）曾因为没有这个条件而被 R44 拒绝，已修，两个"不处理"夹具（同一文件里候选与非候选并存；文件里没有任何查表原型）覆盖。`T v = vld2q_u8(p);` 这类带初始化式的、以及 tuple 形参，同样留给其他规则（未处理时 X-C 仍会拒绝或原样保留，不静默）。
- **NEON 宿主头文件对拆开的查表调用：** `gen_xc_header` 对 `vq?t(bl|bx)[2-4]q?_*` 形态的 intrinsic，把拆成 N 个分量的实参重新组装成 tuple（`vqtbl4q_u8(((uint8x16x4_t){{v_0, v_1, v_2, v_3}}), idx)`，`vqtbx*` 的回退向量放在最前），宿主头文件才能对真实 `arm_neon.h` 编译；夹具 "R44 header" 用 zig aarch64 + qemu-aarch64 运行并与原 intrinsic 比对。NEON 一侧用 `--isa neon --preprocessed --config config-neon-xc.json`，X-C 之后查表调用是 `qcpo_vqtbl4q_u8(&r, &v_0, &v_1, &v_2, &v_3, &idx)`。
- **R41 表的重放：** R41 的表每次运行都从目标头文件机械生成：`r41_table(cfg, …)` 对 x86 配置的第一个 profile（`xnn`）的 `-include` 头文件，对一个空单元执行 `clang -E -dM`（zig clang 20.1.2），取所有体为 `((RT)__builtin_ia32_B((AT)(PT)(p), …, (int)(imm)))` 且参数逐项对应的 `_mm*` 函数式宏，同一内建对应多个宏的丢弃（共 187 项）。重放脚本是本目录的 `r41_table_dump.py`（导入工具本身的 `r41_table`，输出 JSON：配置名、profile、该探测单元包含的全部头文件的 sha256（共 146 个，路径相对仓库根，`@tool/` 表示工具目录）、整张表）：

  ```
  python3 -I rvv_ptr_lower-v114/r41_table_dump.py > r41-table.json
  ```

  头文件目录是 `research/sol-pipeline-comparison-20261030/tools/ziglang/lib/include`（clang 20.1.2 resource include），关键文件的 sha256：`immintrin.h` `523bb6dbaf85ccf72fbd81ca939f631de81fa81088f75097d234b1b4d6cf5c04`，`avxintrin.h` `368a9905c25ccf46014444fc88c54a15f9a5de3be31cef8e159ed9b58f7efbc6`，`avx2intrin.h` `eb2a35ae03975e937db2be1c6f162c7172bf8e782cfe66296129585e7e619853`；本次生成的 `r41-table.json` 的 sha256 是 `8ffd513898d6e71b12f08b1945fd446240d660a57b7411e8b44e9861e88c7e54`（见 REPORT 第 12 轮；该文件在 `logs/r41-table.json`）。头文件的 sha256 变了，表就可能变，重放时先比对这些值。

测试：`rule_tests_v114.py`（R46 正例/拒绝 00–05/负控/X-C 开的正例；R45 正例、拒绝 00–05、两个对照；四个被取代的 v1.13 夹具和 R17 正对照的改写）、`rule_tests_v114b.py`（R44 正例、X-C 正例、拒绝 00–13、"不处理"和关闭开关的对照；R43 在 x86/neon/rvv/hvx 下的正例、"不处理"、关闭开关）。全集 388/388。变异：`regress/mutants114.py`（34 个，每个变异复制一份工具，`old` 串必须恰好出现一次，期望失败的夹具列表非空，且必须逐项都真的失败；变异里有多处冗余检查互相遮蔽，所以这类变异会把所有冗余检查一并去掉）。变异测试框架现在检查每个变异的输出里有 "N/M cases as expected" 行，没有就标 INCOMPLETE（超时被杀的变异不会再被误记为 NO-BITE）。结果见 REPORT 第 12 轮。

### v1.13：R31 括号目标、R34、R39、R40、R41、R42、G1（2026-11-08）

版本串 `rvv_ptr_lower 1.13.0`。基线是 v1.12.1（我的版本）。与 v1.12.1 相比的输出变化只出现在用到上述规则的单元（见 REPORT 第 11 轮的回归表）。

- **G1：** R29 的 `body_kind` 不再把 `__assert_fail` 当作不纯调用（`assert(cond)` 展开成对它的条件调用；它不返回、不写程序可观察的内存）。`assert` 条件本身有调用或副作用时，仍然由 R29 拒绝。因此 NEON 配置里的 `pure_extra: ["__assert_fail"]` 现在是多余的（保留不影响结果）；`pure_extra` 机制本身改用一个非 assert 的被调函数 `probe_ok` 的夹具覆盖。
- **R39 只改主文件里字面写出的 do-while(0)：** 如果 do-while(0) 只出现在宏展开里（例如 XNN_UNREACHABLE 这样的对象式头文件宏，`dump_macros` 不收对象式宏，R39 宏形式不展开它），文本形式不碰它，输出与 v1.12.1 相同；不这样处理时 RVV 的 x32transpose 会被 MACRO 拒绝（回归，已修）。
- **R31：** 赋值目标可以带冗余括号：`(v) = f(..);` 按 `v = f(..);` 处理；`(v) += w` 之类的向量运算符仍被拒绝。
- **R34、R39、R40、R41、R42：** 见规则表。R40 在 `config.json` 里由 `isa.x86` 与 `isa.hvx` 的 `r40_macros` 白名单控制；R41 由 `isa.x86.enable_r41` 控制；R42 随 `enable_xc`。
- **R34 的符号：** 负的字面量（`-2.5f`、`-0.5f`、`-0.0f`）按取负后的 binary32 位型折叠；精确性检查比较的是取负后的值。
- **HVX X-C：** 不在 v1.13 范围；工作量估计见 REPORT 第 11 轮。

测试：`rule_tests_v113.py`（R39 的对象式宏负例（XNN_UNREACHABLE 形状）；G1 正例 + 对照 + 两个拒绝夹具；R39 在 x86/rvv/neon/hvx 配置下的标量正例含宿主 gcc 差分、八个拒绝夹具、负控；R40 x86/HVX 正例、拒绝夹具、白名单负控；R34 标量正例（含宿主 gcc 差分）与九个"原样保留"的负例（含只在 binary64 下精确的 `16777217.0f`）；R41 正例、两个 fail-closed 夹具；R42 与 R31 括号目标正例（含宿主 gcc 差分）、`+=` 拒绝、混合声明拒绝、负控）。

### v1.12.1：G-R24w、R35、R36（2026-11-07）

版本串 `rvv_ptr_lower 1.12.1`。基线是 v1.12。与 v1.12 相比的输出变化只有：含裸整型/指针循环条件的 kernel（R36）、含逗号增量的 `for`（R35）、含被写的按值向量形参的 X-C 单元（G-R24w）；其余文件逐字节相同（版本串除外），回归比较的清单见 REPORT。

- **G-R24w（X-C，所有 X-C ISA：x86、NEON 可选配置）**：单元内 `static` 函数的按值向量形参，如果函数体对它赋值或取地址，不再被拒绝；形参改成 `const T *qcpp_x`，函数体开头插入局部拷贝 `T x; qcp_copy_T(&x, qcpp_x);`（`T x = *qcpp_x;` 的出参形式，因为按值向量初始化 `T x = <变量>` 正是 R32 要消除的形式）。之后函数体里所有对 `x` 的引用保持原样（引用的是局部拷贝），不再改成 `(*qcpp_x)`。没有被写的形参仍然是只读指针，函数体里的引用改成 `(*qcpp_x)`。`lowering.json` 的 `xc.converted_functions[].params[].role` 记为 `const-ptr-copy-in`（只读的是 `const-ptr`）。语义依据：按值形参本来就是调用者实参的私有副本，函数体对它的写入只能被函数体自己看到；局部拷贝在函数入口读一次实参，与按值传递的时刻相同，调用处实参是变量（R24 的既有条件）且不会被被调函数改动（出参 `qcp_r` 与实参不别名，由 R31 的临时变量保证）。仍然被拒绝的：写入方式本身不被 X-C 支持（`v += w` 一类的向量表达式，R31）、非 static 函数、调用处向量实参不是变量等。`finish_params` 里原有的"形参被写"拒绝保留，作为第二道检查，现在只有在 `ref_write` 的两处调用结果不一致时才会触发（正常情况下不可达，没有对应变异体）。
- **R35（所有 ISA）**：见规则表。放在 `normalize` 里，与 R15 同一阶段、同一次遍历；`for` 的 AST 子节点顺序是 `[init, condvar, cond, inc, body]`。
- **R36（所有 ISA）**：见规则表。放在 `normalize` 里；`while`、`for`、`do-while`（含 R15 改写后的条件）都处理。

**R36 对指针的决定（QCP 实测，QCP 2.1.4）：** `for (; n; )`（`size_t`/`long` 之类的宽整型）和 `for (; p; )`（指针）被 QCP 翻译成 `signed_last_nbits (x) (32) <> 0`，即按 32 位截断后比较，高位非零而低 32 位为零的值会被误判为假（复现：W14 的 `dev/q/c/c6.c`）。`while (n)`、`if (n)`、`&&`、`!`、`!= 0`，以及 `int`/`unsigned`/`unsigned char`/`long` 的 `for`，都没有这个问题；`for/while (p != 0)` 对指针也正确。因此：整型和指针一律改写（`e != 0`），不区分循环种类：对 `while` 和 `do-while` 来说这不是 QCP 的需要，只是为了让输出形态统一，改写保持语义。决定记在 REPORT 的决策项里，监督者可以改成"只改写 `for`"，改动是 `visit` 里去掉两个 `r36` 调用。比较、`&&`、`||`、`!`、字面量不改写，因为 QCP 对它们正确，并且保持原文有利于与原版对照。`__builtin_expect(c, 1)`（返回 `long`）也是裸条件，改成 `__builtin_expect(c, 1) != 0`（RVV 的 gemm 类 kernel 里出现，见 REPORT）。

**宏拒绝：** R35/R36 的编辑位置（增量、循环体、条件）必须是文件里的普通文本；如果在宏展开里，`Lowerer.span` 以 MACRO 拒绝，不静默跳过。

测试：`rule_tests_v1121.py`（G-R24w 正例含宿主 gcc 差分、拒绝夹具；R35/R36 在 x86、rvv、neon、hvx 配置下的标量正例含宿主 gcc 差分、`continue` 拒绝（直接、switch 内、嵌套块内）、非块体拒绝、宏拒绝、两个负控）；`rule_tests_v110.py` 的 XR 27 改成"GCC 向量运算符 `v += w` 被 R31 拒绝"（原来的"被写形参拒绝"已不再是行为）。变异测试 `regress/mutants1121*.py`（在 v1.12 的 63 个之上，去掉 1 个被取代的，加 27 个，共 89 个）。

### v1.11：R23b、R33、R37、NEON 打开 R29（2026-11-07）

版本串 `rvv_ptr_lower 1.11.0`。基线是 v1.10；没有新规则事件的 kernel 输出与 v1.10 逐字节相同。

| 规则 | 原形式 | 改写后 | 拒绝条件 |
|---|---|---|---|
| R23b（所有 ISA；R23 的推广） | 一条语句里有多处 `*p++`/`*p--`/`*++p`/`*--p`，每个 `p` 是不同的普通局部变量且在语句里只出现一次；站点可在调用实参里（`h(*p++, 2)`）、`=` 的左端整个左值（`*a++ = *b++;`）、多声明符声明里（每个声明符恰有一处）；语句是复合语句的直接子语句，且是声明或 `x = e;` | 后置：各站点的 `p++` 改成 `p`，语句的 `;` 之后按站点顺序加 ` p += 1; q += 1;`；前置：加在语句之前。互相独立的指针，更新顺序不影响值 | 与 R23 相同的条件，另加：同一指针出现两次、一个声明符里不是恰一处、站点在 `?:`/`&&`/`||`/逗号/`sizeof`/被调用者位置/控制语句头部。NEON 的 maxpool、argmaxpool（三目里的 `*p++`）因此仍被拒绝 |
| R33（x86，`--preprocessed`，需要 `enable_xc` 与 `enable_r33`） | 单元内定义的 intrinsic wrapper：static 或 inline，全部定义带 always_inline，名字匹配 `pure_regex`/`heap_write_regex`，无 pinning 属性，不是 `--entry`，签名里有按值向量 | 在调用被重定向之后删除其定义（连同只被它用的辅助函数，由第二遍 R20 清理）。对它的调用当作 intrinsic 操作 | 被取地址或在调用以外被引用；标量签名的 wrapper 不删；删除后仍有悬挂调用则拒绝（xc_postcheck）。无 `enable_xc` 时不运行 |
| R37（`--isa hvx`） | 语句 `*((VT *)p) = v;`（VT 是 `HVX_Vector`/`HVX_UVector`，p 是指向字符类或 `void` 的非 const 指针，地址里没有向量代码、没有副作用） | `qcp_p_store_<VT>_<元素类型>(p, &v);`，v 是变量、intrinsic 调用或向量 load（后两者先提到临时变量） | p 指向 const；p 指向其他类型；地址里有副作用或向量代码；值是 `?:` 等；对向量数组元素赋值 |

其他 v1.11 改动（均有夹具和变异体）：

- **R20 候选放宽：** 全部声明都是 static 且带 inline 或 always_inline 的函数都是候选（原来要求 `static inline`）。
- **R31 的向量字段 record 拒绝放宽：** 只有被提到（`record_mentioned`）的含向量字段 record 才拒绝；匿名 record 与 typedef 别名仍按提到计。
- **xc_postcheck 修复：** 隐式声明的检测改为"被调函数不是 TU 级声明且类型为 `int ()`"（旧判据在某些 always_inline wrapper 被删除后漏报）。
- **NEON `enable_r29: true`，配 NEON `pure_regex`**（`^v(?!st)[a-z0-9_]+_(?:[suf]|bf|p)(?:8|16|32|64)(?:_x[234])?$`；`vst*` 属 `heap_write_regex`，先检查）。NEON 立即数 intrinsic（`vshrn_n_*`、`vshlq_n_*`、`vmlal_lane_*`、`vsetq_lane_*`、`vgetq_lane_*`、`vst1*`）是展开成 `__extension__ ({...})` 的宏（AST 里是 StmtExpr）：按"逻辑宏调用"处理；宏内部的局部赋值豁免；无副作用的函数式宏（如 `UINT32_C`）算 plain，不使 R29 认为语句不纯。R29 的遍历跳过宏展开体里的复合语句。宏嵌在宏实参里（`walk` 看不见）：若整条语句除此以外没有要提升的东西，语句原样保留、不产生事件；若同一条语句里还有可见的嵌套调用要提升，则拒绝（"function-like macro … used inside the arguments of macro …"）。NEON R30 仍关闭。
- **信任假设：** 名字匹配 `pure_regex` 的宏/函数是纯的，且每个实参只求值一次。这是名字白名单，不分析宏体。

测试：`rule_tests_v111.py`（R23b、R33）、`rule_tests_v111b.py`、`rule_tests_v111c.py`（NEON R29）、`rule_tests_v111d.py`（R37）。变异测试 `regress/mutants111*.py`。`rule_tests.py` 里每个工具子进程（含本机 gcc 编译和运行）有超时（工具 120 s，gcc 120 s，运行 60 s）和 8 GiB 地址空间上限；超时或内存错误算该夹具失败（原因标 TIMEOUT 或 OOM/CRASH），变异测试里据此算"被咬住"并在输出里单列。

## 输出

每个 kernel 生成以下文件：

- `<k>.lowered.c`：首行插入 `#include "qcp_rvv_ptr_ops.h"`。
- `qcp_rvv_ptr_ops.h`：按 AST 签名生成的指针形式包装，内部直接调用真实 intrinsic，例如 `*qcp_r = __riscv_vfadd_vv_f32m4(*qcp_a0, *qcp_a1, qcp_a2);`。它用于编译和差分测试改写后的程序。QCP 证明使用另一份同名的 shim，以数组字段表示向量，附带合同。
- `<k>.lowering.json`：输入和输出的 SHA、parse profile，逐条改写记录（规则、行号、原文、改写结果），用到的指针操作及其规范类型签名（供编写 QCP shim 使用），以及拒绝记录。
- 如果用到 R12，另有 `<k>.r12-expanded.c`（宏展开后、指针化之前的中间文件）和 `r12-derived.c`（供预处理器使用的派生文件）。

## 用法

```bash
python3 -I tools/rvv_ptr_lower/rvv_ptr_lower.py <kernel.c> --out-dir <dir> [--isa rvv|neon|x86|hvx] [--preprocessed] [--entry F]
python3 -I tools/rvv_ptr_lower/validate.py <kernel-dir> --out <dir> [--only k1 k2] [--no-difftest]
python3 -I tools/rvv_ptr_lower/validate_x86.py --out <dir> [--kernels f32-vabs-avx f32-vlrelu-avx-u16] [--preprocessed-unit <unit.c>]
python3 -I tools/rvv_ptr_lower/rule_tests.py [--out <dir>]
```

- `--preprocessed`：输入是已预处理的单个翻译单元，启用 R20（只用于 neon/x86）。
- `validate.py --no-difftest`：跳过 QEMU 差分（缺 SALTy harness 时使用），状态记为 `OK-NODIFF`。
- `validate_x86.py`：x86 的确定性、幂等性、gcc `-mavx` 比特差分；`--preprocessed-unit` 再检查 R20/R21/R22 单元。
- `validate_r23_target.py`：R23 目标 kernel 的 qemu-aarch64 差分（`--normalized` 可传入被篡改的输出做负控）。
- `--entry F`：启用 R25（所有 ISA）。
- `rule_tests.py`：R17/R20/R21/R22/R23/R23b/R25/R26/R27/R28/R29/R30/R33/R37/R38、G-R24w、R35/R36、R34/R39/R40/R41/R42/G1、X-C（x86、NEON）与 HVX、NEON R29、`pure_extra` 的小型夹具，含拒绝用例，退出码 0 表示全部符合预期；`--only <前缀>` 只跑匹配的用例。

`validate.py` 对每个 kernel 检查四项：
- **确定性**：两次运行的输出逐字节相同；
- **语法**：改写结果连同头文件能被解析；
- **幂等性**：对改写结果再运行一次，没有任何改写或拒绝；
- **QEMU 差分测试**：把原版和改写版分别放进上游 SALTy harness，在 VLEN 128/256/512 下运行，要求 stdout 完全相同。harness 唯一的改动是在 `sys_reboot` 前打印所有文件级静态数组的 FNV-1a 哈希。

差分测试是测试证据，不是证明；改写的正确性论证依据是上面的规则表。

## 信任边界

- 被验证的是改写后的程序。从原程序到改写程序这一步由以上规则保证，没有形式化证明。
- clang 解析、R12 宏展开和 harness 编译都依赖固定工具链：zig 0.15.2 / clang 20.1.2。
- **R22 靠名称识别写堆函数。** `heap_write_regex` 只按被调函数的名字匹配，不分析函数体，所以名字不匹配的写堆函数会漏标。这是可以接受的：漏标只会让后续 QCP 证明失败，不会让错误的结论通过（R22 只加注释，不改任何 C token）。
- **R20 的保守边界。** 删除只依据 AST 里的引用、属性和 `alias`/`cleanup` 引用；`#pragma weak`、链接脚本、`-Wl,--undefined` 等工具看不到的引用方式不在范围内，不过被删的函数是内部链接的，外部不能按符号引用它。互相引用的环保守保留。
- **R17 的 `_mm` 确认依赖系统头文件的位置**，不依赖名称；`v*`/`__builtin*` 前缀仍只看名称（见 R17 的已知局限）。
- **R25 的保守边界。** 只看 AST 里的引用和属性；`#pragma weak`、链接脚本等看不到的引用不在范围内。只有在给出 `--entry` 时才删函数，调用者要保证 F 是真正的入口。
- **R27 的保守边界。** 只处理一次完整的函数式宏调用，且按使用处的拼写位置读 `#define` 行；对象式宏、跨宏拼接的语句仍按 MACRO 拒绝。`asm("")` 这类零操作数形式不在批准范围内，拒绝。`__asm` 拼写只被 R27 接受，R14（对齐专用 asm）仍只认 `asm`/`__asm__`（v1.7 行为不变）。R27 不证明编译器在删除前后生成相同的代码，只依据 C 抽象机语义。
- **R28 比舍入更严格。** 只改写能精确表示的十六进制浮点字面量，读回逐比特比较；不精确的一律拒绝，不替用户决定舍入方式。
- **R29 的纯度判断。** 纯调用 = 名称不匹配写内存/写堆的 intrinsic，或无写全局、无写内存、无不纯被调函数的用户函数；`pure_regex` 是排除式（不匹配 store/stream/maskmove/mem* 等）。未知外部函数一律按不纯处理并拒绝。QCP 的承认能力不属于本工具：改写后的程序是否被 QCP 证明，由证明包的门禁决定。
- **R30 只加注释。** `where` 的形参名来自编译器头文件，合同库要对齐；名字对不上只会让 QCP 失败，不会让错误结论通过。
- **R26 只读 lane 0。** 本工具不证明 HVX lane 布局，只依据 C 对象表示规则；lane 布局与 `qcp_p_lane0_*` 的忠实性靠差分测试（qemu-hexagon）。
- **X-C 只改写形式，不改变程序行为。** 论证见 v1.10 一节；宿主差分（-O0/-O2/-O3，`QCP_XC_ALIASCHECK`）和篡改负控是测试证据，不是证明。`qcpo_*` 合同与 intrinsic 语义是否一致属于合同库审查。
- 生成的头文件把每个指针操作定义为对原 intrinsic 的直接调用。QCP shim 与 intrinsic 语义是否一致，是另一项需要单独审查的工作，不在本工具范围内。

## v1.19：R52 已初始化/逐分量初始化 tuple 的投影

来源：c11 x32-transposec 与 c17 x32-packw-gemm-goi。仅在 NEON X-C 配置下开启，`enable_r52` 缺省为 true，放在 R44 之后、R29/X-C 之前。其他 ISA 与默认非 X-C NEON 的行为不变。

支持 `uint32x2x2_t` 普通自动局部：从库 intrinsic `vzip_u32` 初始化的 tuple，或者逐分量赋值初始化的 tuple。机械处理 `.val[0]`、`.val[1]` 的读取和完整赋值。整数下标目前限源码字面量 0/1（含后缀、受支持的十六进制拼写）；动态索引和其他常量表达式均拒绝。R52 不把未初始化 cell 建模为任意已初始化值。

- 读取：先声明独立的 `uint32x2_t` 临时，调用 `qcpo_tuple_get_uint32x2x2_t(&tmp, &tuple, k)`，原表达式替换为普通临时变量。
- 写入：先完整计算右侧向量到独立临时，再调用 `qcpo_tuple_set_uint32x2x2_t(&tuple, &tmp, k)`。例如 `t.val[0] = vld1_lane_u32(p,t.val[0],1)` 保持 get → lane load → set 的顺序。只改当前分量，另一分量保持。
- 整体更新：只额外允许 `t = vld2_lane_u32(p, t, lane)`；交给现有 X-C 的同源赋值规则，先写独立 tuple 临时，再整体 copy，避免输出与输入别名。
- 原声明无初始化式时，分量 set 带 `/*@ where(partial) */`，选择统一库的 mixed-cell 规格；包括后续的分量写入。消费者需在证明中处理 mixed/full 转换，不能把未初始化的另一分量假定为已初始化。原声明由 vzip 初始化时使用默认 full 规格。
- 宿主头生成 get/set 宏，分别执行 `*(d) = (s)->val[k]`、`(d)->val[k] = *(s)`；是实际执行的宿主体，不是合同。宏启用既有 `QCP_XC_ALIASCHECK`。`*.proto.h` 只有对应原型；正式合同必须来自统一库 v1.6.1。`xc.tuple_providers` 记录 get/set 的使用，实际 provider 名称如上。

拒绝：volatile、static/extern/thread-local、多个声明符、非普通块局部；非 vzip 初始化；不是直接块语句的使用、条件求值/sizeof 下的投影、嵌套写入；对 tuple 或分量取地址、数组衰变、整体复制/传参/返回、其他整体赋值；下标不是 0/1 字面量；源位置无法核对；用户在输入里重定义受支持的 intrinsic。原 BRIEF 的“只赋值一次”在监督者 MSG-02-ctool 中已明确扩大为允许 c17 的分量更新与自源整 tuple lane load；其他整体赋值仍拒绝。按 AST 声明身份追踪引用，嵌套同名局部互不混淆。

原生头文件的 `vst1_u32`、`vst1_lane_u32`、`vld1_lane_u32` 宏实参用 clang spelling location 核对，按同一源区间去重，不编辑系统头或其临时对象。R52 活跃时，X-C 在处理逻辑 intrinsic 调用后跳过宏内部的实现语句，防止把编译器头文件的 `__ret` 当作 kernel 局部。预处理 shim 路径也受支持。再运行工具时，已经生成的指针调用不再触发 R52。

语义依据：[ACLE Vector array data types](https://arm-software.github.io/acle/main/acle.html#vector-array-data-types) 规定 tuple 是包含 `val` 数组的结构，元素是对应向量类型。因此 `.val[k]` 是第 k 个向量子对象；读取是值复制，赋值只更新该子对象。统一库 v1.6.1 以 `unsigned int s[4]` 表示本类型，两个分量对应 cell 0–1 和 2–3。get/set provider 负责保持该表示对应关系。临时只在原直接块语句之前引入，不跨控制流；右侧所有读取先于写回，tuple 无地址逃逸及整体传递，因此同分量读写保持原有可观察效果。此依据不依赖将 ACLE tuple 指针强制解释为另一种对象。

验收入口：`python3 check_v119.py --jobs 32 --run-dir <空目录>`。检查固定工具/库文件 SHA256、35 RVV + 40 NEON + E1 冻结输入的逐字节回归、规则夹具、变异、c11/c17 O0/O2 QEMU 差分。新差分逐 cell 比较完整输出缓冲区，包含未改写槽。`--only` 是部分运行，状态不得 rc=0。历史 R48 的三项内存实验正例按当前政策不执行，普通数组正例及拒绝/开关/不适用夹具均执行。正式结果和边界见 `../REPORT-v119.md`。

## v1.20：R53 整数实参 floor 的整数结果

来源：c09/c10 原版 NEON 的 QCP-019。版本 `rvv_ptr_lower 1.20.0`，基线为冻结 v1.19；配置 `enable_r53` 缺省开启，所有 ISA 在最初 AST 解析后执行，先于宏展开和其他规范化。

仅处理标准库 `floor(E)`：AST 的被调声明必须来自配置所钉住 libc include 目录中的 `math.h`，签名为 `double(double)`、无函数体；同名的用户声明、定义（即使出现在调用后面）、函数指针和宏均拒绝。不会凭名称或 `BuiltinAttr` 推定身份。预处理输入失去系统头身份时也拒绝，消费者应对冻结原版先执行 R53，再进行证明用预处理。

在参数的隐式整数到 double 转换之前检查 E 的整数类型，保留源码里的显式转换；支持普通 C 整数、typedef、enum 和 `_Bool`。扩展的 `__int128`、`_BitInt` 不在本版支持范围。调用到外层的路径只能经过括号，随后必须立即有隐式或显式的整数转换（包括 `_Bool`）。浮点实参、浮点返回/存储、弃值、先参与浮点算术或额外浮点 cast 的情况均以 R53 拒绝。只替换调用本身为 `qcp_floor_i64((long long)(E))`，外层转换和 E 的求值位置保持，E 恰好求值一次；不提升到条件或循环之外。输入占用 provider 标识符时拒绝。

生成物：源码附加不带合同的 `long long (qcp_floor_i64)(long long x);` 声明；`qcp_floor_i64.proto.h` 仅声明；`qcp_floor_i64_host.h` 提供宿主宏 `((long long)floor((double)(x)))`。声明的函数名加括号，使同一生成源码可以在包含宿主函数式宏后编译。差分 harness 必须 include 实际生成的宿主头（若另有向量包装头也须 include），执行真实的 wrapper/copy 体，不重定义它们。正式 QCP 合同只取统一 common 库；本工具不编写合同、Require 或公理。

语义依据：[WG14 N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf) §6.3.1.4、§7.12.9.2。在本工具固定的 binary64 double 环境，数学整数 E 满足 |E| ≤ 2^53 时转换精确；floor 对整数值 double 返回自身；在目标整数可表示且原转换有定义时，转回得到 E。统一 provider 的范围是更保守的 |x| ≤ 2^53−1，由其库合同的 Require 显式承担，工具不证明此条件。范围外不是一概 UB：若原 double→整数超出目标类型的可表示范围，则原程序有 UB；若仍有定义，也不据此承诺本规则在合同外等价。

特别是 unsigned 64 位 E：消费者必须先证明**原 E** 在精确整数范围内并可无损转为 long long，再应用 provider 合同；仅验证 cast 后的 x 落在范围内不足以排除无符号到有符号转换后的折返值。原目标转换的可表示性也须保留为源程序前提。c09/c10 的已有行数条件 C-005 可供消费者完成这些义务；本交付不宣称已经完成消费者的整核证明。

验收入口：`python3 check_v120.py --jobs 32 --run-dir <空目录>`。逐字节回归比较冻结 v1.19，仅扣除版本串；只允许含本形态的输入变化。主套件保留既有 R52 等夹具（沿用不执行三项历史 R48 内存实验的政策），新增 R53 正负例、宿主 O0/O2 比较与变异。c09/c10 各在 O0/O2 下跑完整 256-cell 输出差分，覆盖 7 行与 252 行批次边界、向量与尾部通道边界、三种 stride 和输入模式。`--only` 始终记录 partial=true 并返回非零；正式结果见 `../REPORT-v120.md`。

原生 NEON X-C 对 c09/c10 另有既存 R31 宏赋值限制，v1.19 与本版均拒绝该路径；本轮完整 kernel 差分使用默认 NEON 规范化路径，未生成向量 copy/provider，实际执行原 intrinsic。证明消费者按“原版先 R53，再预处理进入 X-C”的顺序使用，不将丢失系统头来源的预处理 floor 调用冒认成标准库。额外的 QCP 前端门禁使用工具实际生成的源码，只验证新调用的类型与符号执行，合同来自钉住的统一 common 开发库。

## v1.21：R53 按实参整数类型的符号性选择 provider

本节取代 v1.20 关于“全部转成 long long”的说明。监督者 MSG-02-ctool2 指出 unsigned64→signed64 会触发 QCP-017；旧版仅做符号执行、未编译生成 goal 的前端门禁不足以排除此问题。v1.20 作为历史交付保留，新执行器版本为 `rvv_ptr_lower 1.21.0`。

R53 的标准库身份、整数实参、立即整数转换、宏/同名函数拒绝和单次求值限制保持。仅按 E 在参数转换之前的 AST 类型选择：

| E 类型 | 替换调用 | 宿主实现 |
|---|---|---|
| 有符号整数 | `qcp_floor_i64((long long)(E))` | `(long long)floor((double)x)` |
| 无符号整数（包括 `_Bool`） | `qcp_floor_u64((unsigned long long)(E))` | `(unsigned long long)floor((double)x)` |

整数 typedef 使用 clang 的 canonical 类型；不看赋值目标的符号性，也不剥掉 E 中原有的显式转换。普通 char、enum 的符号性随目标与编译选项变化：工具在临时诊断单元内，将该调用替换为 `__builtin_choose_expr(((__typeof__(E))-1) < ((__typeof__(E))0), 0LL, 0ULL)`，读取 clang 所选择表达式的 AST 类型。typeof 的 E 不求值；诊断源码不进入生成物，原 E 的运行时求值和外层转换保持。无法确认则拒绝。夹具覆盖显式 `-fsigned-char`、`-funsigned-char` 及有符号/无符号枚举。

只为实际用到的 provider 生成声明和 `qcp_floor_{i64,u64}.proto.h`、`qcp_floor_{i64,u64}_host.h`，其中没有合同。保留标准库 floor 的系统头身份检查，两个 provider 名称和宏均做冲突拒绝。事件记录源类型、目标类型、选择的 provider 与范围义务；无符号表达式绝不新增到有符号 provider 参数的转换。原目标转换原样保留，其定义性和 QCP 支持情况仍由调用方处理。

两个合同均从统一 common v1.6.5 引用：i64 范围为 `-(2^53-1) <= x <= 2^53-1`，u64 范围为 `x <= 2^53-1`，非负性由参数类型提供。宿主宏实际执行上述 floor 与整数转换；本工具不编写或改变 provider 合同。对所支持的标准整数宽度，同符号的 64 位参数转换保留 E；范围内 integer→binary64 精确，floor 保持整数值，返回原整数。原目标的 double→整数越界可能是 UB；不承诺合同范围外等价。

验收入口改为 `python3 check_v121.py --jobs 32 --run-dir <空目录>`：完整历史夹具、五种 signed/unsigned 宽度、bool/char/enum、边界值、两种强制 char 配置和 provider 分流变异；与冻结 v1.20 的 114 输入逐字节回归；c09/c10 默认 NEON 输出必须只调用 u64 provider，并重新跑 O0/O2 QEMU 全缓冲区差分。前端门禁以工具实际输出同时测试 size_t（unsigned long long）、native unsigned long、有符号 long long，在 common 的 CHAR/UCHAR 两种配置下运行 QCP，冷编译共享依赖并编译新生成的 Coq goal。另将 unsigned 参数改回旧 i64 路径，要求负对照被拒绝，不能只看“Successfully finished symbolic execution”。这是调用接口和目标类型验收，不是整核 VC 证明。

原生 NEON X-C 的既存 R31 限制及“先原生 R53、再证明用预处理/X-C”的消费者顺序保持；默认 NEON 结果用于真实 kernel 差分。所有新代码、合同依赖、基线和工具链均钉住 SHA256；仅复制工具目录后从异地副本完整重跑。`--only` 保持 partial=true、非零退出；正式结论见 `../REPORT-v121.md`。

## v1.22：R54–R57（W41，2026-11-13；E2 的 w33/w35/w36 请求）

版本串 `rvv_ptr_lower 1.22.0`，基线是仓库 v1.21.0。`config.json`、`config-neon-xc.json` 不改（新开关用 `cfg.get(..., True)`，缺省开启）。**不改变任何原先被接受输入的输出**：新规则只在原先被拒绝的形态上起作用（见"不变性"）。规则表：

| 规则 | 适用条件 | 改写 | 语义依据 | 拒绝／不动 |
|---|---|---|---|---|
| R54（`--isa hvx`；R37 及向量 load 的扩展；无开关） | `*((VT *)p)` 作向量读，或 `*((VT *)p) = v;` 作向量写，VT 是 `HVX_Vector`/`HVX_UVector`，`p` 指向 `uint32_t`/`int32_t`/`int`/`float`（脱糖后 `unsigned int`/`int`/`float`；写 `unsigned int *` 这种带空格的拼写不支持，同 `unsigned char *`） | 与原有字符类 pointee 同形：`qcp_p_load_<VT>_<元素拼写>(p)`、`qcp_p_store_<VT>_<元素拼写>(p, &v)`；元素拼写取指针类型里写的名字（`uint32_t`、`int32_t`、`int`、`float`），原型用脱糖类型（`unsigned int *`、`int *`、`float *`） | 一次 `HVX_UVector`/`HVX_Vector` 访问就是对 `p` 起的 128 字节的一次向量 load/store（vmemu/vmem），与 `p` 的静态元素类型无关；小端下 32 个 32 位元素的 lane 顺序即内存字节顺序，所以以元素类型命名只是让统一库合同选用相应的内存谓词（`UIntArray`/`IntArray`/`FloatArray`）。工具只改写调用形式，不写合同；库里必须有同名合同（见 REQUEST-INTRINSIC H1）。严格别名在证明层面不起作用（QCP 的存储是字节/cell 模型），原 XNNPACK 代码本来就这样写 | 其他 pointee（16 位、64 位、`double`、指向指针）、指向 const 的写、地址里有副作用或向量代码：仍以 `VECEXPR` 拒绝，与原有字符类相同 |
| R55（非 `--preprocessed`；`enable_r55`） | 主文件里 `#define M(x) x`（或 `M(x) ( x )`，单参数，主文件里唯一一次 `#define`，没有 `#undef`，一行内无注释），且 `clang -E -dM` 的最终宏表里仍是同一定义；语句 `v = M(v);`（也可是不带花括号的 `if/else/while/do/for` 的体；整条语句从 `v` 起直接写在主文件，不来自别的宏），AST 为 `v = v`，`v` 是同一个 `VarDecl`/`ParmVarDecl`，非 volatile，类型不是 struct/union/数组；标记 `v`、`M`、括号的文本形态必须是 `v\s*=\s*M\s*\(\s*v\s*\)\s*;` | 整条语句换成 `; /* R55 removed: <原语句文本> */`（空语句，控制流位置不变） | C11 6.10.3：宏替换是纯文本替换，展开后是 `v = v;`。6.5.16.1p2/p3：简单赋值把右操作数的值存入左对象；两边是同一个非 volatile 对象、同一类型，所存的值就是刚读到的值，对象没有变化；两个操作数之间没有其他求值，无副作用，所以整条语句不可观察。若 `v` 此时不确定（未初始化的自动变量），原语句读它本来是 UB，删除只是精化。struct/union 因为填充字节的赋值语义而排除 | 不同变量、右端不是裸变量（`ID(v + 0)`、`ID((v))`）、volatile、聚合类型、宏体不是恒等（`((x)+0)`）、宏有多处定义或 `#undef`、语句来自另一个宏的展开、无 `v = v;` 的宏：都不动（不报错，由后面的规则决定，行为同 v1.21） |
| R56（非 `--preprocessed`；`enable_r56`；排在 R12/R39/R40 之后） | 主文件里 `#define A(p1, …, pn) F(p1, …, pn)`：恰一次 `#define`、无 `#undef`、一行内无注释、形参互异且非可变参数；宏体是 `F(` 实参列表 `)`，实参列表恰是形参按原顺序各出现一次，没有常量实参、转换、嵌套调用、`#`/`##`；`F` 是普通标识符而非关键字（`sizeof` 等），在最终宏表里**不是宏**（对象式也不是），并且在 AST 里是已声明的函数；`A` 在主文件的每个代码位置（不在注释、字符串、预处理行里）都写成 `A(` 且位于 `#define` 之后、实参个数等于形参个数 | 每个使用点只把标识符 `A` 换成 `F`，括号和实参原样；`#define` 保持原样 | C11 6.10.3：`A(e1,…,en)` 展开为 `F(e1',…,en')`（`ei'` 是实参的完全宏展开），重扫描后因 `F` 不是宏而不再变化；直接写 `F(e1,…,en)` 时实参同样先完全宏展开。两者逐 token 相同。工具再做一次自检：改写前后主文件全部顶层声明的 AST 签名（节点种类、运算符、名字、类型、字面量值、转换、被引用声明；去掉位置和 `__FILE__` 路径）必须逐项相同，否则 `INTERNAL` 拒绝 | 任一使用点不是 `A(` 形态、使用在定义之前、`F` 是宏／函数指针变量／未声明、形参重排、重复、常量实参、转换、`#undef`／多处定义：该宏**整个不动**（不报错） |
| R57（R29 的扩展，随 `enable_r29`，另有 `enable_r57`，x86/NEON） | R29 的语句形态里，顶层赋值的左端不是普通变量而是解引用 `*E`（可经括号、转换），`E` 无副作用：只含变量、整数/字符字面量、转换、成员和下标读取、`+ - * / % << >> < > <= >= == != & \| ^`、一元 `- + ~ ! * &`；没有调用、赋值、自增、`?:`、`&&`、`\|\|`、逗号，任一节点的类型都不是 volatile；整条语句里除这条顶层赋值外没有别的赋值或自增 | 与 R29 对 `x = f(g(..))` 完全相同：把嵌套的纯调用依次提成 `const T qcpv_hN = g(..);` 放在语句之前，原处换成 `qcpv_hN` | C11 6.5.16p3：赋值的两个操作数的值计算彼此无序，存储的副作用在两者之后。`E` 无副作用、不含调用，被提升的是 R29 已有判据下的纯调用（不写存储、不改状态；读取允许），所以把它们挪到语句之前求值，既不改变 `E` 的值，也不改变被读存储的内容；存储仍在所有值计算之后；每个提升的调用在原程序里被无条件求值恰好一次（路径上无 `?:`/`&&`/`\|\|`/逗号/`sizeof`，R29 原判据）。`*p++ = …` 先由 R23 化为 `*p = …; p += 1;` 再进入本规则 | 下标目标 `p[i] = …`、复合赋值 `*p += …`、`E` 里有调用、赋值、自增、volatile、`?:`：仍按 R29 拒绝；其余 R29 条件（嵌套调用必须纯、不在 `?:` 下、至多一个外层非纯调用）不变 |

- **R55/R56 的位置：** `normalize` 之前，R39 之后；`R56` 先于 `R55`，两者之后各重新解析一次。R56 另有 AST 签名自检（见表）。事件记在 `rewrites` 里：R56 每个使用点一条（`original` 是宏名，`rewritten` 是函数名）；R55 每条被删语句一条。
- **R55/R56 不报错的原因：** 这两条只在形态完全吻合时起作用，其余一律不动，所以对没有这类宏的输入（包括所有已批准包）输出逐字节不变；不吻合的用法仍由后面的规则（X-C 的 R31、HVX 的 MACRO 等）按 v1.21 的方式拒绝。
- **R55 的 X-C 交互：** v1.21 里 `vacc = xnn_pre_store_impl(vacc);` 在 R31 报 `assignment text … is not 'vacc ='`；删除之后 R31/R32 看到的是空语句。
- **R56 的 X-C/HVX 交互：** 原来 X-C 把 `xnn_load_impl(i0)` 当成宏 intrinsic（`qcpo_xnn_load_impl`，形参类型错成 `int`），HVX 报 `MACRO: call through macro … which is not a trivial HVX forwarding macro`；改写后它们是对头文件 `static inline` 函数的普通调用（`qcpo_xnn_loadu_s8` 等；按规定要证明函数体或进统一库），HVX 走 `qcp_p_<函数名>`。
- **不变性：** 逐字节回归见 `work/REPORT.md`：对 158 个已记录输入（35 RVV + 40 NEON 的 v1.21 冻结输入、E1 的 A-neon/Bopt-rvv、w01/w06–w10 及其它 E2/E3 包的 `impl/` 原版，含 NEON X-C 与 c11 预处理单元）用 v1.21.0 与本版各跑一次，全部文件逐字节相同（仅扣除版本串），唯一的变化是 w36 的 `x24-transposec-4x4-ssse3.c`（v1.21.0 以 R29 拒绝，本版接受）。
- **测试：** `rule_tests_v122.py`：R54 正例 1 + 拒绝 8；R55 正例 3（x86/NEON/RVV）+ 开关 1 + HVX 联合 1 + 不动 9；R56 正例 3 + 开关 2 + 不动 16；R57 正例 2（含 R23 联动，宿主 gcc 执行原程序与降级程序比较）+ 开关 1 + 拒绝 9。旧夹具 R37 的"int 指针存储被拒绝"改为 int16 指针（`int32_t`/`int`/`float` 现在被接受，见 R54）。变异检查 `scripts/mutants.py`：24 个变异全部被夹具抓住（`work/REPORT.md`）。
- **w35 T3（嵌套作用域同名局部的 α 改名）：** v1.22 未做；用户 2026-11-15 批准后作为 R59 在 v1.23 实现，见末尾 v1.23 节。
### R58：do-while → `while (1)`/`break`（opt-in，用户 2026-11-14 批准；来源 w34 T1）

| 规则 | 适用条件 | 改写 | 语义依据 | 拒绝 |
|---|---|---|---|---|
| R58（`--do-while-normalise`，即 `cfg["enable_r58"]`；**缺省关闭**；在 `normalize`（R15/R16/R36）之后、R28 之前；非预处理与预处理输入都可） | `do { S } while (C);`：`S` 是复合语句；没有 `continue` 绑定到该循环（嵌套的 for/while/do 里的 `continue` 属于内层，switch 不捕获 `continue`，故 switch 里的算数）；`C` 没有赋值/自增（R15/R16 已经把 `--n`、`n--` 这类移到了体尾；其余的由 `NORMCOND` 在更早处拒绝）；`do`、`while (C);` 是普通文本，`do` 与 `{` 之间、`}` 与 `while` 之间没有注释；`C` 不含 `//` 注释；`S` 顶层声明的名字（变量、typedef、函数、枚举常量、标号）不出现在 `C` 的标识符里 | `while (1) { S if (!(C)) break; }`：`do` 换成 `while (1) `，在体的收尾 `}` 前插入 `if (!(C)) break;`，删去 `while (C);` | C11 6.8.5.2：`do` 的体先执行，每次体执行完之后求值 `C`，为 0 即离开；6.8.5.1/6.8.6.3：`while (1)` 永不因控制表达式离开，`break` 结束最内层循环。新形式在每次体（的正常出口，即 `S` 执行完毕）之后求值 `C` 一次，为 0 就 `break`，等价于原来的"控制表达式为 0 则离开"；`C` 的求值（含调用）发生在同一程序点、同一次数。`S` 里的 `break` 在两种形式里都结束同一循环；`goto` 进出循环的目标不变。**`continue` 排除**：原版里它跳到 `C` 的求值，新版里它跳回循环头、跳过 `if`，含义改变。**捕获检查**：原版 `C` 在 `S` 的作用域之外，新版放进了 `S` 的块里，所以 `S` 顶层声明的名字若出现在 `C` 里，会被重新绑定到体内的同名变量（嵌套块里的声明包围不了 `if`，不影响）。这是保守的名字检查（成员名同名也拒绝） | `continue`（含 switch 内的）、体不是块、条件含 `//`、`do`/`while` 周围有注释、`C` 的名字被体顶层声明捕获（`R58`）；条件有赋值/自增（`NORMCOND`）；循环来自宏展开（`MACRO`） |

- **为什么 opt-in：** 工具缺省输出里 do-while 保持不变，历史包的输出逐字节不变。只有消费者显式传 `--do-while-normalise`（`check.py` 要把这个参数写进命令行和 ledger）才改写；`config.json` 不改。
- **用途与证据：** QCP 2.1.4 在 do-while 附近的符号执行有段错误（QCP-006 类；W08 pK6、w26 的 `bh` 循环、w34 的 HVX 行循环）。`scripts/qcp_repro.py`：W08 `pK6.c` 与按 w26 形态写的最小例，原 do-while 形式 QCP 段错误（SIGSEGV），经本规则后在 `while (1)` 前写循环头不变式，QCP 到 `Successfully finished symbolic execution`（rc=0）。w34 的 HVX 目标经本规则得到 `rows -= 1; … if (!(rows != 0)) break;`，与请求里手写的 `out36` 形态一致（请求记录该手写形态 QCP 通过）。注意：不变式的位置由 do-while 的"体后"变成 `while (1)` 的"循环头"，这是消费者的注解步骤，不是工具的输出。
- w35 T3：见 v1.23 的 R59。

- **测试（R58）：** 正例 5（x86/NEON/RVV/HVX、体内局部名未被条件提及，宿主 gcc 执行原程序与改写程序比较）、缺省关闭 1、拒绝 8；变异 5 个。

## v1.23：R59 局部变量遮蔽的 α 改名（opt-in，2026-11-15；来源 w35 T3，用户批准）

版本串 `rvv_ptr_lower 1.23.0`，基线是仓库 v1.22.0（含 R54–R58）。`config.json`、`config-neon-xc.json` 不改；命令行开关 `--alpha-rename-shadowed`（即 `cfg["enable_r59"]`），**缺省关闭**，所以缺省输出与 v1.22.0 逐字节相同。

| 规则 | 适用条件 | 改写 | 语义依据 | 拒绝（`R59`，整个输入被拒） |
|---|---|---|---|---|
| R59（`--alpha-rename-shadowed`；在 R56/R55 之后、R41/R20 之前；非预处理与预处理输入都可） | 主文件里某个函数的块作用域（复合语句或 `for` 头）内声明了局部变量 D，而在 D 声明处，同一函数的外层作用域里已有同名的局部变量或形参 O 可见（作用域用 clang AST 逐个复合语句/`for` 维护，声明在其声明符之后才进入作用域；函数外的全局、类型名、函数名不算） | 把 D 的声明名和 AST 里指向 D 的**全部** `DeclRefExpr` 的标识符换成 `<name>__s<depth>`（depth = 声明所在的嵌套层数，函数体为 1）；若该名字已在程序里出现（主文件所有标识符以及 AST 里的所有声明名）或已被前面的改名占用，就在末尾加 `_` 直到唯一；外层的 O 以及 D 声明之前对 O 的使用一字不动 | 纯词法的 α 改名。每个标识符的绑定由 clang 决定：D 的使用点就是引用 D 的 `DeclRefExpr`，D 的作用域内没有别的东西能引用到 D（块作用域，C11 6.2.1）；新名字在整个程序里没有出现过，所以不会捕获或被捕获，也不改变任何其他声明的可见性（O 在 D 作用域里本来就被遮蔽，改名后只是不再被遮蔽，D 声明前对 O 的使用本来就绑定到 O）。变量的类型、初始化、求值顺序、存储期和地址都不变，故程序行为不变。工具另做两道自检：(1) D 的作用域区间（从 D 的声明名到所在复合语句/`for` 的末尾）内所有拼写为该名字的 token（去掉注释、字符串、预处理行）都必须是已改的位置，否则拒绝（成员名、`asm` 命名操作数、`typeof` 里的使用等无法分类的情形）；(2) 改写后重新解析，全部顶层声明的 AST 签名（局部变量与形参按声明顺序编号而不是按名字）必须与改写前逐项相同，否则 `INTERNAL`——即每个使用点仍绑定到同一个声明 | D 或 O 的声明、或 D 的任一使用不是主文件的普通文本（宏展开里、宏实参里、其他文件里）；D 或 O 是 `static`/`extern`；D 被取地址（`&D`）或是数组类型；该函数里有标号或 `goto`；D 的作用域里有无法归类的同名 token |

- **动机：** QCP 按源码里的变量名给局部变量的内存格命名（`&("i0")`）。内层块重声明同名局部后，外层的格仍在 VC 左端，却无法在内层的 Assert 里再被命名；QCP 的逻辑不是仿射的，这些格丢不掉，VC 左端比右端多出 1–11 个格而无法证明（w35 在 RVV 目标上复现；x86 原版和上游 HVX 模板实例化都有同样的嵌套重声明，`impl/` 与 `targets/` 不能改）。E1 c05 曾用用户签字的人工补丁解决（首组 11 个名字加 `first_`），本规则把它做成机械规则。
- **证据（w35 的真实输入）：** x86 `s8-maxpool-9p-minmax-sse41-u16.c`、`u8-maxpool-9p-minmax-sse2-u16.c` 与 HVX 目标 `s8-/u8-maxpool-9p-minmax-hvx-u128.c`：各 83 处改名（`i0..i8`、`o`、`c` 共 11 个名字的声明与使用，后续遍的 `__s4`），无拒绝（先经 R56/R55，所以宏别名和恒等宏已不在）。VC 平衡：按 x86 源的作用域结构写的标量骨架（`scripts/mkskel.py`；名字、嵌套、`i1..i8` 的 R48 形态与原版一致，向量操作和指针表读取略去），QCP 符号执行后，w35 的 `vc_shape2.py`：不改名时 9 条 VC 的左端比右端多 11 个格（`L11 R0`）、另一条 `L21 R288`；改名后 63 条蕴含全部平衡（`L=R`）。这是骨架上的证据，不是完整 x86 kernel 的 QCP 运行（w35 目前没有 x86 的整核注解单元）。
- **限制：** 凡是使用点在宏展开或宏实参里的都拒绝。NEON 的 `vld1q_f32(i0)` 在 clang 的 `arm_neon.h` 里是宏，所以 R59 对 NEON 的 maxpool（E1 c05，w05 的 f32-maxpool）拒绝（c05 仍用其签字补丁）。若需要，可在用户裁定后放宽为"宏实参里单纯的名字 token 允许改名"（AST 签名自检会拦住字符串化等改变值的情形）；本版按监督者要求不放宽。
- **测试（R59）：** `rule_tests_v122.py`：正例 5（x86/NEON/RVV/HVX/预处理单元；嵌套块、`for` 头、三层、同级块、形参被遮蔽、名字冲突，宿主 gcc 执行原程序与改写程序比较）、缺省关闭 1、不改动 1（同级块同名、局部遮蔽全局）、拒绝 10（宏实参使用、宏体使用、宏声明、static 遮蔽、被遮蔽的 static、取地址、数组、成员名、typeof、标号）；变异 12 个，全部被抓住。

## v1.23.1：R59 的比较器修复（T7）与 R60（T8）（2026-11-16；来源 w35）

版本串 `rvv_ptr_lower 1.23.1`，基线是仓库 v1.23.0。`config.json`、`config-neon-xc.json` 不改；新开关 `--brace-case-body`（`cfg["enable_r60"]`）缺省关闭，T7 的修复不改变任何缺省输出，所以缺省下与 v1.23.0 逐字节相同。

**T7（R59 的缺陷）：** 主文件含匿名 struct/union 时，`R59 changed the binding structure` 的 `INTERNAL` 误报。原因：AST 里匿名类型的类型名带着被解析文件的路径和位置（`struct (unnamed struct at <path>/pre.c:2:17)`、`struct params::(unnamed at <path>:2:17)`），原文件与改写后重新解析的副本（`pre.r59.c`）的路径不同，改名还会移动同一行里后面的列。修复：`ast_binding_signature`（以及同样依赖类型名的 `ast_signature`，R56 的自检）把形如 `(unnamed [struct|union|enum] at …)`、`(anonymous … at …)` 的拼写按**出现顺序**编号成 `(anonymous <kind> #N)`；比较仍逐项进行，不放宽其他任何字段（节点种类、运算符、名字（局部变量按声明顺序编号）、类型、值、转换、被引用声明）。不同的匿名类型仍然得到不同的编号，所以把两个匿名类型对调会被发现。

| 规则 | 适用条件 | 改写 | 语义依据 | 拒绝（`R60`） |
|---|---|---|---|---|
| R60（`--brace-case-body`；在 R59 之后、R23 之前；非预处理与预处理输入都可） | `case N:` 或 `default:` 标号的子语句（标号后的那一条语句）是表达式语句（AST 节点不是 `…Stmt`，如 `*d++ = *input++;`） | 只把这一条语句包进花括号：`case 3: { *d++ = *input++; }`；其后的语句、`__attribute__((fallthrough))`、下一个标号一字不动 | C11 6.8.1：标号语句的子语句只有一条语句；6.8.2：复合语句里的单条语句与单独出现时语义相同（块里没有声明，不引入新标识符，作用域不变）；switch 的控制转移只看标号位置，直通（fall-through）靠后续语句顺序，不受影响。动机：R23 只改写复合语句的直接子语句，标号子语句位置的 `*p++` 它拒绝（`xnn_load_tail_safe_*` 的 15 路直通 switch）。工具自检：改写前后全部顶层声明的 AST 签名逐项相同，其中"case/default 的单一子语句是只含一条表达式的复合语句"按该表达式比较，否则 `INTERNAL` | 标号后直接是声明（clang 接受为扩展，这里拒绝）；子语句不是普通主文件文本（来自宏）；子语句不紧跟标号冒号。其他子语句（复合语句、`break`、`return`、`if`、再一个标号、带属性的语句等）不动，也不报错 |

- **R60 与 R23 的交互：** 包住以后，R23/R23b 把 `{ *d++ = *input++; }` 改写成 `{ *d = *input; d += 1; input += 1; }`（w35 的 `t8.c`：6 处 R60，R23 随后改写，`*d++` 不再出现，直通属性保留）。
- **测试（`rule_tests_v122.py`）：** T7：R59 正例 2（含匿名 struct/union、同一行里重命名在匿名类型之前，宿主 gcc 执行原程序与改写程序比较；w35 的 `t7.c` 预处理形式）。R60：正例 5（x86/NEON/RVV/HVX/预处理的 w35 `t8.c`；宿主 gcc 执行 9 个 n 值的 switch 前后比较：直通、`break`、叠放标号、已有花括号、`default`）、缺省关闭 1（R23 照旧拒绝）、无改动 1、拒绝 2（宏来源、标号后的声明）；变异 7 个（匿名类型按原拼写比较、非表达式也包、接受标号后声明、缺省开启、结构自检不展开、只处理第一个标号）全部被抓住。

## v1.23.2：R61 向量变量的自赋值（opt-in，2026-11-16；来源 w35 T10）

版本串 `rvv_ptr_lower 1.23.2`，基线是仓库 v1.23.1。`config.json`、`config-neon-xc.json` 不改；新开关 `--drop-vector-self-assign`（`cfg["enable_r61"]`）缺省关闭，缺省输出与 v1.23.1 逐字节相同。

动机：预处理路径上，kernel 自己的 `#define xnn_pre_store_impl(x) x` 与 `vacc = xnn_pre_store_impl(vacc);` 展开成 `vacc = vacc;`。R55 只在非预处理路径、看得见宏时才能删它；预处理之后宏已不存在，X-C 的 R32 又把向量自赋值作为 `R32: self-assignment of the vector variable` 拒绝。

| 规则 | 适用条件 | 改写 | 语义依据 | 不动 |
|---|---|---|---|---|
| R61（`--drop-vector-self-assign`；在 R60 之后、R41/R20 之前；预处理与非预处理输入都可） | 表达式语句 `v = v;`（右端可多一对括号 `v = (v);`），两端是同一个局部变量或形参 `v`（AST 里是同一个 `VarDecl`/`ParmVarDecl`，非 `static`/`extern`），`v` 的类型是按值的向量类型（`is_vec`），**类型上没有任何限定符**（`const`、`volatile`、`restrict`、`_Atomic` 的拼写在 `qualType` 与 `desugaredQualType` 里都不出现），且不是向量元组（struct/union，如 NEON 的 `float32x4x2_t`）；语句是块的直接语句或不带花括号的 `if/else/while/do/for` 的体；整条语句写在主文件普通文本里 | 整条语句换成 `; /* R61 removed: <原语句文本> */`（空语句，控制流位置不变） | C11 6.5.16.1p2：简单赋值把右操作数的值存入左操作数指定的对象。两侧是同一个对象、同一类型，所存的值就是刚读到的值，对象不变；赋值运算符的两个操作数之间没有其他求值，没有副作用。向量类型的值就是其全部 lane，没有填充位，复制不丢信息。`volatile` 的读写是可观察的，`_Atomic` 的读写是原子操作，所以含这些限定符（及 `const`、`restrict`，保守起见）的一律不删。若 `v` 此时不确定（未初始化的自动变量），原语句读它本来是 UB，删除只是精化。元组是 struct，赋值语义涉及成员复制，不在本规则范围 | 限定了的向量变量、元组、标量（`n = n;`）、两个不同变量之间的赋值（那是 R32 的拷贝）、宏展开出来的语句、取地址的间接 `*p = *p;`：不动，也不报错（之后的规则按原样处理或拒绝） |

- **与 R55 的关系：** R55 在非预处理路径上能删"恒等宏的自赋值"，对标量也适用；R61 在预处理路径上删同形的向量自赋值。两者独立，可同时开。
- **证据：** w35 的 x86 预处理单元（`x86pre/{s8,u8}/pre.c`，带 `--alpha-rename-shadowed --brace-case-body`）：不加 `--drop-vector-self-assign` 时 `R32: self-assignment of the vector variable vacc`；加上之后各删 4 处 `vacc = vacc;`，工具 rc=0（s8 366 条、u8 367 条改写）。
- **测试（`rule_tests_v122.py`）：** 正例 2（x86 X-C 非预处理：块语句、括号形式、`if/else`、`while`、`for`、`do` 的无花括号体，宿主 gcc 执行原程序与降级程序比较；预处理单元（关 X-C）里的 `vacc = vacc;`）、缺省关闭 1（仍被 R32 拒绝）、不动 4（volatile 向量（预处理，关 X-C）、NEON 向量元组、宏展开的自赋值、标量 `n = n;` 与不同向量间的拷贝）；变异 6 个（volatile 也删、元组也删、宏语句也删、标量也删、不处理无花括号体、缺省开启）全部被抓住。

## v1.23.3：R62–R64 QCP 解析不了的 GNU 属性（opt-in，2026-11-17；来源 w35 T11）

版本串 `rvv_ptr_lower 1.23.3`，基线是仓库 v1.23.2。`config.json`、`config-neon-xc.json` 不改；三个开关各自独立，缺省全部关闭，缺省输出与 v1.23.2 逐字节相同。动机：QCP 2.1.4 的前端解析不了预处理后的 x86 maxpool 单元里的三种 GNU 属性写法（w35 `scratch/inl_try.py`：去掉属性后同一文本可以解析，`static inline` 本身可以）。

| 规则 | 适用条件 | 改写 | 语义依据 | 拒绝（`R62`/`R63`/`R64`） |
|---|---|---|---|---|
| R62（`--drop-always-inline`；预处理与非预处理都可） | 主文件里有函数体的函数，其**自身**声明里（不是从前一个原型继承的）带 `AlwaysInlineAttr`，文本是 `__attribute__((__always_inline__))` 或 `always_inline`（括号内外的空白任意）、且是该 `__attribute__((...))` 里唯一的属性 | 删去整个 `__attribute__((...))`（及其后的一个空白，避免双空格）；`inline`/`static` 关键字和其他属性不动 | `always_inline` 只要求编译器内联，C 抽象机的行为不依赖它：函数体、链接性、可调用性都不变；删除后编译器可以自行决定是否内联，可观察行为相同 | 属性与别的属性在同一个列表里；属性来自宏展开 |
| R63（`--drop-fallthrough-attr`） | `AttributedStmt`，只带一个 `FallThroughAttr`，子语句是空语句，文本是 `__attribute__((fallthrough));`、`__attribute__((__fallthrough__));` 或 `[[fallthrough]];` | 整条换成空语句 `;`（保持它作为 `case` 之间的语句，也避免标号后没有语句） | 直通属性只是向编译器声明"这里是故意直通"，抑制 `-Wimplicit-fallthrough`；控制流本来就由语句顺序决定，空语句不改变它。`[[fallthrough]]` 在 C23 里也是"空语句加属性"，没有其他语义 | 属性语句的形状不是"唯一的 fallthrough 属性加空语句"；来自宏展开；拼写不在上面三种里 |
| R64（`--local-aligned-sidefile`） | 函数体内的自动存储局部**数组**变量（非 `static`/`extern`）带自身的 `AlignedAttr`，实参是常量 2 的幂，文本是 `__attribute__((aligned(N)))`（或 `__aligned__`，位置在类型前或声明符后），且是该属性列表里唯一的属性 | 删去该属性，原处留注释 `/* R64: aligned(N) recorded in alignments.json */`；同时把 `{function, variable, type, alignment, line}` 按出现顺序写进输出目录的 `<stem>.alignments.json`（只要开了开关就写，没有记录时 `alignments` 为空表）；记录的名字是 R64 运行时的最终名字（R59 之后） | **不是纯粹的无损删除**：`aligned(N)` 是编译器对变量地址的保证（`&a % N == 0`），原程序可能依赖它（如要求 16 字节对齐的 `_mm_load_si128`）。删去后该保证不再体现在程序文本里，所以必须由消费者在 side file 的指引下把它变成显式的断言或合同前提（地址 `% N == 0`，来源是编译器兑现的属性）；工具不替消费者写这个断言，也不静默丢掉它。属性不影响数值语义以外的任何东西 | 非数组局部、`static`/`extern` 局部、`_Alignas`、与别的属性同列表、实参不是常量、来自宏展开。全局变量、形参上的对齐属性不处理（也不报错） |

- **结构自检（三条都有）：** 改写后重新解析，全部顶层声明的 AST 签名必须与改写前一致，其中只忽略各自对应的属性节点（`AlwaysInlineAttr`/`FallThroughAttr`（含 `AttributedStmt` 外壳，按空语句比较）/`AlignedAttr`）；其他任何差异报 `INTERNAL`。
- **继承的属性：** 先写在原型上的 `always_inline`，定义只是继承，R62 不动（原型不是定义，不处理）；原型上的属性仍留在文本里，若 QCP 也解析不了需要另外处理。
- **w35 的真实输入：** x86 `pre.c`（s8），带 `--alpha-rename-shadowed --brace-case-body --drop-vector-self-assign` 再加三个新开关：R62 31 处、R63 15 处、R64 1 处（`xnn_load_tail_safe_s8` 的 `padded`，16，`pre.alignments.json`），输出里剩下的 4 处 `__attribute__` 都是 typedef 上的（`__vector_size__`、`__aligned__(1)`），不在本请求范围内。
- **测试（`rule_tests_v122.py`）：** R62：正例 3（x86/NEON/HVX，四种写法含奇怪空白、位置在前、与别的属性并列，宿主 gcc 执行比较）、缺省关闭 1、继承不动 1、拒绝 2（共享列表、宏）；R63：正例 2（三种拼写，宿主 gcc 执行比较；x86/RVV）、缺省关闭 1、拒绝 1（宏）；R64：正例 1（三个局部数组、两个函数、前缀与后缀写法，全局不动，side file 内容逐项核对，宿主 gcc 执行比较）、缺省关闭且不写 side file 1、无记录时写空表 1、拒绝 5（非数组、static、`_Alignas`、共享列表、宏）；三者在预处理单元上联用 1。变异 12 个全部被抓住。

## v1.23.4：R65 `(intptr_t) p + e` → `(uintptr_t) p + e`（opt-in，2026-11-17；来源 w37 T1）

版本串 `rvv_ptr_lower 1.23.4`，基线是仓库 v1.23.3。`config.json`、`config-neon-xc.json` 不改；开关 `--unsigned-intptr-arith`（`cfg["enable_r65"]`）缺省关闭，缺省输出与 v1.23.3 逐字节相同。

动机：x8-packw x86 源有 `weights = (const int8_t*)((intptr_t) weights + nc * kc);`。QCP 2.1.4 对指针到有符号 64 位整数（`long long`）的转换报 `Constant size is too large`（要构造常量 2^64，同 QCP-017 一族），但接受 `(uintptr_t) p`。`scripts/qcp_r65.py`：自包含单元（`intptr_t` 为 `long long`）上，原文 QCP rc=1 `The constant is: 0x010000000000000000`，工具输出 `Successfully finished symbolic execution`。

| 规则 | 适用条件 | 改写 | 语义依据 | 拒绝（`R65`）/不动 |
|---|---|---|---|---|
| R65（`--unsigned-intptr-arith`；在 R64 之后、R41/R20 之前；预处理与非预处理都可） | 二元运算 `A + B` 或 `A - B` 的一个操作数是 `(intptr_t) P`：`P` 是指针，转换种类是 `PointerToIntegral`，类型拼写恰为 `intptr_t`；且通常算术转换把它**立即**再转换（`IntegralCast`）为一个无符号整数类型 U，U 与 `intptr_t` 的位宽相同（位宽按目标：x86_64/aarch64/riscv64 为 LP64，`long` 是 64 位；其余目标（hexagon）`long` 是 32 位）；`uintptr_t` 在程序里声明为同宽的无符号整数类型；转换写在主文件普通文本里 | 只把该处的 `(intptr_t)` 换成 `(uintptr_t)`；其余文本不动 | 指针转整数是实现定义的（C11 6.3.2.3p6），GCC 与 clang 都文档化为保持位模式（同宽、不改变位）。因此 `(intptr_t) P` 与 `(uintptr_t) P` 位模式相同（N 位）。把 N 位有符号值转换成同宽的无符号类型 U，是对 2^N 取模，位模式不变；`(uintptr_t) P` 本来就是 N 位无符号，转换成同宽的 U 是恒等。所以两个表达式在 U 里的值相同，和式、差式的值与类型都不变，只是转换来源的类型名变了。位宽相同是必需条件：U 更宽时，有符号值会符号扩展，`(uintptr_t)` 会零扩展，二者不同（夹具里 hexagon 配置下 `unsigned long long` 操作数不改写） | 和式是有符号的（另一操作数是 `int`、`ptrdiff_t`、`unsigned int`、`long long` 等）、被转换的不是指针、转换在比较等其他上下文：不动，不报错。拒绝：`uintptr_t` 未声明、或不是同宽的无符号类型；`(intptr_t)` 来自宏展开；转换文本不是 `(intptr_t)` |

- **为什么不改成 `weights + nc * kc`（同元素类型的指针算术）：** 对 `int8_t` 元素大小确实是 1，但不是等价改写：指针算术在结果越出对象（含越过末尾一格以外）时是未定义行为，而整数算术不是；`size_t` 乘积再加到指针上，还要求与对象边界相关的前提，模型层面就是另一个程序。`(uintptr_t)` 路线保持整数算术不变，只换转换的类型名，是更窄的改写。
- **结构自检：** 改写后重新解析，全部顶层声明的 AST 签名必须一致，其中 `(unsigned U)(intptr_t) P` 与 `(uintptr_t) P`（含外面可能的同宽整数转换）按同一个"指针转无符号"节点比较，类型比较用脱糖类型（和式的 typedef 外观 `size_t`/`unsigned long` 会随操作数变化）；其他差异报 `INTERNAL`。
- **真实输入：** w37 `x8-packw-x8c8-gemm-goi-avx2.c`（`--isa x86`）：1 处（`weights = (const int8_t*)((uintptr_t) weights + nc * kc);`），原文已是 `(uintptr_t)` 的 `out = …` 两处不受影响。
- **测试（`rule_tests_v122.py`）：** 正例 4（x86/NEON/RVV，`+`、`e + (intptr_t) p`、`-`、`unsigned long long` 与 `size_t` 操作数，宿主 gcc 执行比较；预处理单元里 `long long` typedef）、缺省关闭 1、hexagon（ILP32）宽操作数不改写 1、不动 1（int、`ptrdiff_t`、`unsigned int`、`long long`、整数的 `(intptr_t)`、比较）、拒绝 3（`uintptr_t` 未声明、位宽不同、宏）；变异 7 个全部被抓住。

## v1.23.5：R66 `(ptrdiff_t|long long|int64_t) E` → `qcp_conv_u64_s64(E)`（opt-in，2026-11-17；来源 w35 T12）

版本串 `rvv_ptr_lower 1.23.5`，基线是仓库 v1.23.4。`config.json`、`config-neon-xc.json` 不改；开关 `--u64-conv-provider`（`cfg["enable_r66"]`）缺省关闭，缺省输出与 v1.23.4 逐字节相同。

动机：QCP-017。QCP 2.1.4 把 `size_t → ptrdiff_t` 这类 64 位无符号到 64 位有符号的转换翻成 `signed_last_nbits x 64`，要构造常量 2^64，报 `Constant size is too large`，整个单元无法符号执行（maxpool 的 `for (ptrdiff_t k = (ptrdiff_t) kernel_elements - 9; …)`）。库 v1.7.1 的 `common/common_contracts_v171.h` 提供无函数体的合同 `long long qcp_conv_u64_s64(unsigned long long x)`，本规则负责把转换换成对它的调用。**输出文本里不发声明**（合同来自库）；工具内部解析时通过一个只给 clang 用的预包含头声明它（不进入输出）。

| 规则 | 适用条件 | 改写 | 语义依据 | 不动 / 拒绝 |
|---|---|---|---|---|
| R66（`--u64-conv-provider`；在 R65 之后、R41/R20 之前；预处理与非预处理都可） | 主文件文本里的**显式**转换 `(T) E`（AST：`CStyleCastExpr`，`IntegralCast`）：`T` 的拼写是 `ptrdiff_t`、`long long`（`long long int`）、`int64_t`、`long`（`long int`）、`ssize_t`、`intptr_t`、`intmax_t` 之一，脱糖后是有符号 `long`/`long long` 且在该目标上为 64 位；`E`（转换前、隐式转换之后的操作数类型）是 64 位无符号整数类型（`size_t`、`uint64_t`、`unsigned long`/`unsigned long long` 在该目标上为 64 位） | `(T)` 换成 `qcp_conv_u64_s64(`，在操作数末尾插入 `)`（括号外的优先级不变；嵌套的匹配转换不重叠） | C11 6.3.1.3p3：无符号值转换为不能表示它的有符号类型时，结果是实现定义的（或产生实现定义的信号）；GCC、clang 与项目的所有目标 ISA 都把结果定义为 E 对 2^64 取模再按二补码解释，这正是合同的 `conv_u64_s64`（库头注释同此，环境前提"二补码目标"，库用真实编译器在 x86-64 与 riscv64/aarch64/hexagon 的 QEMU 上做差分）。E < 2^63 时与原转换相等。位宽取决于目标：x86_64/aarch64/riscv64 的 `long` 是 64 位；hexagon 的 `long` 是 32 位，只有 `long long` 的目标才改写 | **不动（不报错）：** 其他位宽的目标或来源（`(long long) ui` 的 `unsigned int`、`(int) u`）、有符号来源、无符号目标、`(double) u`、其他拼写（自定义 typedef）、**隐式转换**（`ptrdiff_t m = n;`，QCP 对它同样报错，本规则不覆盖，需要时由源码或另一条规则处理）。**拒绝（`R66`）：** 匹配的转换来自宏展开；程序里已经出现 `qcp_conv_u64_s64` 这个名字 |

- **结构自检：** 改写后重新解析（用只给 clang 的预包含头声明提供者），比较全部顶层声明的 AST 签名：`(T) E`（u64→s64）与 `qcp_conv_u64_s64(E)`（实参上的同宽整数转换不计）按同一个节点比较；同宽同符号性的 64 位整数转换（`long` ↔ `long long`）不可见，64 位 `long` 的目标上 `long`/`long long` 的类型拼写视为相同（因为提供者返回 `long long`，而原转换的结果类型是 `ptrdiff_t` = `long`；两者宽度、符号性相同，值域相同）；其他差异报 `INTERNAL`。
- **重跑自己的输出：** 输出里有未声明的 `qcp_conv_u64_s64` 调用；输入文本含这个名字时，预包含头（只为解析）自动加上，所以对输出再跑一遍工具不会因为未声明而失败（夹具的幂等性检查依赖它）。
- **证据（`scripts/qcp_r66.py`，`probe/r66/q/`）：** 自包含单元 `ptrdiff_t k = (ptrdiff_t) kernel_elements - 9;`（`size_t` 是 `unsigned long long`、`ptrdiff_t` 是 `long long`）：原文 QCP rc=1，`The constant is: 0x010000000000000000`；工具输出加一个替身合同（`Ensure emp`，只为检验翻译；真正的合同来自库）后 `Successfully finished symbolic execution`。w35 的 x86 预处理单元（`pre.c`，s8，带前面所有开关）：`for (ptrdiff_t k = qcp_conv_u64_s64(kernel_elements) - 9; …)`，输出里没有提供者的声明。
- **测试（`rule_tests_v122.py`）：** 正例 3（x86/NEON/RVV：多种目标拼写、`size_t`/`uint64_t`/`unsigned long long`/表达式来源，2^63 与 2^64−1 附近的值，宿主 gcc 执行：提供者在宿主上用不带转换的二补码公式定义，比较原程序与改写程序；预处理单元里 `long long` typedef 的 maxpool 形状）、缺省关闭 1、hexagon（ILP32）只改写 `long long` 目标 1、拒绝 2（宏、程序已含提供者名）；变异 7 个全部被抓住。

## v1.23.6：R66 也改写写在宏实参里的转换（opt-in，2026-11-19；来源 w37 T13）

版本串 `rvv_ptr_lower 1.23.6`，基线是仓库 v1.23.5。`config.json`、`config-neon-xc.json` 不改；开关仍是 `--u64-conv-provider`（缺省关闭，缺省输出与 v1.23.5 逐字节相同）。

问题：v1.23.5 的 R66 对"起止位置不是普通主文件文本"的转换一律拒绝，包括手写在宏调用**实参**里的转换（`USE((long long) n)`、`qcpo__mm256_set1_epi64x(r, (int64_t) kc)`）；这类转换的全部文字（类型和操作数）都写在主文件里，只是外面的调用是宏。

| 规则 | 适用条件 | 改写 | 语义依据 | 拒绝（`R66`） |
|---|---|---|---|---|
| R66（扩展） | 在 v1.23.5 的 R66 条件之外：转换的起点和终点 token 要么都是普通主文件文本，要么都是**同一次宏调用的实参** token，且拼写位置在主文件里（clang 的 `spellingLoc` 在主文件、`expansionLoc.isMacroArgExpansion`，且两端的 `expansionLoc` 相同）；转换的类型名和操作数之间的文字（`(T)` 之后到终点）括号平衡 | 与 v1.23.5 相同：按**拼写位置**把 `(T)` 换成 `qcp_conv_u64_s64(`，在操作数末尾插入 `)`；宏定义和宏调用的其他部分不动 | 实参在替换到宏体之前先完全宏展开，替换进去的是已展开的实参 token；把实参里的 `(T) E` 写成 `qcp_conv_u64_s64(E)` 只改变实参这一段的 token，宏体怎么用这个实参都不变，值与 v1.23.5 的非宏情形一样（C11 6.3.1.3p3，二补码目标）。若宏体对该实参用了 `#`（字符串化）或 `##`，改写会改变字符串值或标识符，这由结构自检（字符串字面量的值在 AST 签名里）发现并以 `INTERNAL` 拒绝 | 转换的文字来自宏体（`#define SIGNED(x) ((long long) (x))`，或 `#define LL (long long)` 只提供类型）；转换跨宏边界（操作数在宏体里结束，如 `(long long) MAC2(n)` 的 `MAC2` 以体里的 token 结尾；或终点是另一次宏调用的实参 token，如 `(long long) IDM(n)`）；宏建立转换（`CASTOF(long long, n)` 的括号来自宏体）；宏对该实参字符串化（`INTERNAL`） |

- **R29 的配合（顺带修复）：** 改写出的 `qcp_conv_u64_s64(E)` 在嵌套调用里（如 `_mm256_blend_epi32(v0, _mm256_set1_epi64x(qcp_conv_u64_s64(unaligned_load_u64(w1))), 0x0C)`）会被 R29 当作"不纯的被调函数"拒绝；R66 有记录时把 `qcp_conv_u64_s64` 加进 `pure_extra`（合同 `Require emp  Ensure __return == conv_u64_s64(x@pre) && emp` 是纯的）。v1.23.5 对这类嵌套语句会失败；w37 的 x86 源（`x8-packw-x8c8-gemm-goi-avx2.c`）现在 rc=0，32 处转换（64 条事件）。
- **结构自检** 不变（`(T) E` 与 `qcp_conv_u64_s64(E)` 按同一节点比较，同宽 64 位整数转换不计）。
- **测试（`rule_tests_v122.py`）：** 正例 3：宏实参里的转换（嵌套宏、多实参、`(int64_t) u * 2`、括号里的操作数，含 `unsigned` 来源保持不变，宿主 gcc 执行比较）、预处理单元里带宏的写法、R66 与 X-C 联用（提供者被识别为纯，宿主 gcc 执行带生成头的降级程序）；拒绝 5（宏体里的转换（原有）、对象式宏提供类型、操作数在宏体里结束、操作数在另一次宏调用里结束、宏建立转换）+ 字符串化 `INTERNAL` 1；变异 4 个新增（只处理普通文本（即回到 v1.23.5）、去掉两端上下文与括号平衡两道防线、不拒绝宏体 token、不把提供者登记为纯）全部被抓住。

## v1.23.7：R17b 预处理单元里的 `_mm*` 被调函数身份（opt-in，2026-11-20；来源 w36 T14）

版本串 `rvv_ptr_lower 1.23.7`，基线是仓库 v1.23.6。`config.json`、`config-neon-xc.json` 不改；开关 `--trust-intrinsic-vocabulary`（`cfg["enable_r17b"]`）缺省关闭，仅 `--isa x86 --preprocessed` 有效，缺省输出与 v1.23.6 逐字节相同（该开关只会把原来的 `STATIC` 拒绝变成接受）。

动机：R17（以及共用同一检查的 R45）把函数内的 `static const` 数组改成自动数组，前提是没有被调函数会保留数组的地址（静态数组的地址在函数返回后仍有效，自动数组的不是）。检查靠"被调的 `_mm*` 是编译器内建或在系统头文件里声明的"来确认。预处理单元（`gcc -E -P`，shim 声明）里 `_mm256_loadu_si256` 的声明没有系统头文件位置，所以 `x64-transposec-4x4-reuse-multi-avx` 的 `static mask_table` 被拒绝（同一源文件非预处理时被接受）。

| 规则 | 适用条件（全部满足） | 效果 | 语义依据 | 仍然拒绝（`STATIC`） |
|---|---|---|---|---|
| R17b（`--trust-intrinsic-vocabulary`；x86 预处理） | 数组作为实参传给 `_mm*` 被调函数，且：(a) 单元里该名字只有原型声明，整个单元里没有任何同名函数有函数体；(b) 该名字在 x86 profile 的**系统内在函数头文件**里被声明为函数（工具用 profile 的头文件解析一个空 stub 翻译单元得到这张表，每次运行解析一次），且匹配 ISA 的 `pure_regex`（只读，排除 store/stream/maskmov/prefetch 等）；(c) 系统头文件里的签名在接收数组的每个实参位置是指向 const 的指针，返回类型不是指针，不是可变参数；(d) 单元里的声明形参个数与头文件相同，且在这些位置也是指向 const 的指针 | R17/R45 的这一项检查通过；改写本身仍是 R17/R45 原有的（数组去掉 `static`，浮点数组按 R45 外提）；结果 JSON 里多一个 `r17b_vocabulary_accepted`（被调函数名、实参位置、头文件签名），每次接受都留痕 | 检查的目的只是保证被调函数不保留数组地址。满足 (a)–(d) 的名字就是系统头文件里的那个内在函数（单元里只有它的声明，函数体由合同库给出），内在函数无状态，只通过 const 指针读数组，不返回指针，所以不会保留地址；只靠名字不够（`_mm256_my_ext` 也匹配 `pure_regex`），所以以头文件里真实声明的名字为准，签名也取头文件的。数组在单元里仍然必须是 const | 单元里同名函数有函数体；名字头文件里没有；非 const 的形参（头文件或单元里）；形参个数与头文件不同；`pure_regex` 排除的名字（`_mm_stream_load_si128` 即便带 const 也拒绝）；不是 `_mm*` 的被调函数；其他 R17/R45 的拒绝条件不变 |

- **非预处理路径不受影响**（那里被调函数的系统头文件位置本来就可确认）。
- **证据：** w36 `x64/dev/avx/unit-avx.i`（`--isa x86 --preprocessed --do-while-normalise --entry xnn_x64_transposec_ukernel__4x4_reuse_multi_avx`）：不加开关 `STATIC: static mask_table passed to _mm256_loadu_si256, which is not a compiler builtin or a function declared in a system intrinsic header`；加开关 85 条改写（R17×1、R31×61、R38×12、R29×8、R58×3），`r17b_vocabulary_accepted` = `[_mm256_loadu_si256, 位置 0, "__m256i (const __m256i_u *)"]`。
- **测试（`rule_tests_v122.py`）：** 正例 2（预处理、关 X-C 的临时配置：整张表传入、`&tbl[2]` 加转换）、缺省关闭 1、拒绝 7（同名有函数体、头文件里没有的名字、单元里非 const 形参、形参个数不同、store 内在函数收到表、`pure_regex` 排除的 `_mm_stream_load_si128`、非 `_mm*` 被调函数）；变异 7 个（信任有函数体的、不应用 `pure_regex`、信任头文件里没有的名字、单元里形参可非 const、不比较形参个数、不记录接受、缺省开启）全部被抓住。

## v1.23.8：`--lp64-view`（opt-in，仅 `--isa hvx`，2026-11-22；来源 w35 T13/T15，用户已签 `[VEKTO-M-ilp32]`）

版本串 `rvv_ptr_lower 1.23.8`，基线是仓库 v1.23.7。`config.json`、`config-neon-xc.json` 不改；开关 `--lp64-view`（`cfg["lp64_view"]`）缺省关闭，缺省输出与 v1.23.7 逐字节相同。

问题：Hexagon 是 ILP32，`--isa hvx` 的解析目标是 hexagon，`size_t` 是 `unsigned int`（32 位），R66 的"64 位无符号来源"条件对 `(ptrdiff_t) kernel_elements` 不成立，不改写。但 HVX 单元交给 QCP 时经 `hvx_types.h` 把 `size_t` 写成 `unsigned long long`、`ptrdiff_t` 写成 `long long`（QCP 只有 64 位视图），QCP 对该转换同样报 QCP-017。用户 2026-11-22 签了 `[VEKTO-M-ilp32]`：HVX 单元在 QCP 的 LP64 视图下证明，而 Hexagon 本身是 ILP32。

| 规则 | 适用条件 | 效果 | 语义依据与前提 | 不动 / 拒绝 |
|---|---|---|---|---|
| `--lp64-view`（只与 `--isa hvx` 一起接受；与 `--u64-conv-provider` 一起才有改写效果） | R66 的条件里，位宽改按 QCP 的 LP64 视图、按类型**写出来的名字**（typedef 名，不看 Hexagon 的脱糖）判断：转换目标拼写为 `ptrdiff_t`、`intptr_t`、`int64_t`、`long long` 之一，且操作数类型拼写为 `size_t`、`uintptr_t`、`uint64_t`、`unsigned long long` 之一；转换仍须是主文件文本里的显式 `IntegralCast`（宏实参里手写的也行，规则同 v1.23.6）；原有按目标位宽的条件仍然照常适用（`uint64_t`、`unsigned long long` 来源本来就是 64 位） | 改写为 `qcp_conv_u64_s64(E)`，合同与 RVV/x86 的 R66 相同（`conv_u64_s64`，库 v1.7.1）；结果 JSON 增加 `lp64_view`：`{enabled, condition: "VEKTO-M-ilp32", meaning, r66_rewrites_relying_on_it}`（有改写没改写都记录，开了开关就写），包可以据此证明自己依赖 `[VEKTO-M-ilp32]` | 在 QCP 的视图里（`hvx_types.h`）这些名字就是 64 位，转换就是 u64→s64，与 RVV/x86 的 R66 同一事实（C11 6.3.1.3p3，二补码）。**这与真实 Hexagon 不严格等价，前提由 `[VEKTO-M-ilp32]` 承担：** Hexagon 上 `(ptrdiff_t) E` 是 32 位无符号→有符号，改写后提供者按 64 位运算再赋给 32 位的 `ptrdiff_t` 变量时低 32 位相同（如 `k = (ptrdiff_t) n - 9`），但**不经赋值就继续参与的表达式**（如 `(ptrdiff_t) n / 2`）在 `n ≥ 2^31` 时 64 位与 32 位的结果可能不同。包的证明域（所有尺寸 < 2^62，且 32 位目标上本来不会超过 2^32）与 32 位回绕行为不在本规则的保证里 | `unsigned int`/`uint32_t` 来源、`(long)` 目标（`long` 在两种视图里宽度不同，拼写不在集合里）、失去 typedef 名的表达式（`n + 1u` 在 Hexagon 上类型是 `unsigned int`，名字不在集合里）：不动，不报错（QCP 以后会对它们报错，这是有意的：不替证明方猜宽度）。**拒绝（`LP64VIEW`）：** 与 `--isa x86/neon/rvv` 一起用 |

- **结构自检：** 视图下重新解析后按 QCP 的读法比较：`(T) E`（按拼写 u64→s64）与 `qcp_conv_u64_s64(E)` 是同一节点，隐式整数转换不可见，所有整数类型的拼写统一为 `INT`（两种视图恰恰在整数位宽上不一致，类型名本身不能再作为比较依据）；节点种类、运算符、名字、字面量值、字符串值、被引用的声明仍逐项比较，其他差异报 `INTERNAL`。这比缺省模式的自检弱（缺省模式比较类型），因此只在该开关下使用。
- **证据（w35 的 HVX 目标）：** `targets/{s8,u8}-maxpool-9p-minmax-hvx-u128.c`（`--isa hvx --alpha-rename-shadowed --u64-conv-provider --lp64-view`）：rc=0，s8 229 条、u8 229 条改写（比不加开关多 2 条），第二遍循环头 `for (ptrdiff_t k = qcp_conv_u64_s64(kernel_elements) - 9; k > 0; k -= 9)`，`lp64_view.r66_rewrites_relying_on_it` = 2；不加 `--lp64-view` 时（v1.23.7 行为）没有 `qcp_conv_u64_s64`。输出里没有提供者的声明。
- **测试（`rule_tests_v122.py`）：** 正例 1（hvx：`size_t`→`ptrdiff_t`、`uintptr_t`→`intptr_t`、`uint64_t`→`int64_t`、`unsigned long long`→`long long` 改写；`unsigned int`/`uint32_t` 来源、`(long)` 目标保持；JSON 记录；**宿主（LP64 视图）执行原程序与改写程序比较**，多个量级的值）、不加开关 1（只有本来就是 64 位的转换被改写，没有 `lp64_view` 记录）、与 x86/neon/rvv 一起用被拒绝 3（`LP64VIEW`）、不带 `--u64-conv-provider` 只记录 1、失去 typedef 名的表达式不动 1；变异 6 个全部被抓住。

## v1.23.9：R64b（`aligned(N) static const` 局部数组）与 R67（HVX 类型化指针的 `HVX_UVector` 访问）（opt-in，2026-11-22/23；来源 w36 T16/T17）

版本串 `rvv_ptr_lower 1.23.9`，基线是仓库 v1.23.8。`config.json`、`config-neon-xc.json` 不改；缺省输出与 v1.23.8 逐字节相同。

### R64b：`__attribute__((aligned(N))) static const T a[K] = {…};`（`--local-aligned-sidefile`）

动机：x24 SSSE3 内核预处理后有 `__attribute__((__aligned__(16))) static const uint8_t posK[16] = {...};`（`_mm_load_si128` 需要 16 字节对齐）。R17 只认 `static` 开头的声明，属性在前就报 `could not locate the static keyword`；R64 只处理自动数组，拒绝 static。

| 规则 | 适用条件 | 效果 | 语义依据 | 不动 / 拒绝 |
|---|---|---|---|---|
| R64b（并入 R64，仅在 `--local-aligned-sidefile` 下） | 函数体内的数组局部变量，`static`、类型以 `const` 开头、非 volatile、有初始化式（R17/R45 的前提），带自身的 `AlignedAttr`，实参是常量 2 的幂，文本是 `__attribute__((aligned(N)))`/`__aligned__`（属性在 `static` 之前或声明符之后）且是该属性列表里唯一的属性 | 与 R64 完全相同：删去属性（留注释），把 `{function, variable, type, alignment, line}` 按出现顺序记进 `<stem>.alignments.json`（格式不变）；随后 R17（整型等）或 R45（浮点）照常把它改成自动 `const` 数组（只读、地址不逃逸、字面量初始化式的条件由它们检查；不满足则整个输入被 `STATIC` 拒绝） | R17 已论证"static const 初始化式相同、只读，改成自动数组值不变"；对齐属性只影响地址，不影响数值语义，编译器对 static 和自动变量的 `aligned(N)` 都兑现，所以保证不变，只是不再出现在程序文本里，由消费者按 side file 把它变成显式前提（`[VEKTO-M-local-aligned]`）。属性从不静默丢弃：没有 side file 记录就不删 | 不加开关：行为与 v1.23.8 相同（属性在前的写法仍被 R17 以 `STATIC` 拒绝）。加开关后仍拒绝（`R64`）：非 const 的 static 数组、没有初始化式、与别的属性同列表、非数组、`_Alignas`、来自宏；地址逃逸由 R17 拒绝（`STATIC`） |

- **证据：** w36 `scratch/x24flow_final/unit-ssse3.i`（`--isa x86 --preprocessed --trust-intrinsic-vocabulary --do-while-normalise --local-aligned-sidefile --entry xnn_x24_transposec_ukernel__4x4_ssse3`）：不加 `--local-aligned-sidefile` 仍 `STATIC: could not locate the static keyword`；加开关 rc=0，208 条改写（R64×6、R17×6、…），`unit-ssse3.alignments.json` 有 6 条（`pos0..pos5`，`const uint8_t[16]`，16），输出里没有 `static const` 和 `__aligned__`。
- **测试：** 正例 1（属性在前和在后、一个二维数组、两个函数；side file 逐项核对；宿主 gcc 执行比较）、不加开关 1（仍 `STATIC`）、拒绝 5（非 const、无初始化式、共享列表、地址逃逸、标量）；变异 2 个新增（静态非 const 也接受、无初始化式也接受）全部被抓住。

### R67：`*(HVX_UVector*)E`，E 是指向 16/64 位整数的指针（`--hvx-typed-uvector`，仅 `--isa hvx`）

动机：XNNPACK 的 HVX 内核大量使用类型化指针；R37/R54 只接受字符类、`void` 与 `uint32_t`/`int`/`float`，其余以 `VECEXPR` 拒绝。w36 的冻结目标 `x64-transposec-16x16-reuse-switch-hvx.c`（`const uint64_t* input, uint64_t* output`）在第 44 行被拒。

| 规则 | 适用条件 | 效果 | 语义依据（C 别名） | 不动 / 拒绝 |
|---|---|---|---|---|
| R67（`--hvx-typed-uvector`；与 `--isa hvx` 一起；其他 ISA 报 `R67` 拒绝） | `*((const HVX_UVector*) E)`（读）或 `*((HVX_UVector*) E) = V`（写，非 const，无副作用），`E` 是指向整数类型的普通对象指针，脱糖后是 `short`/`unsigned short`/`long`/`unsigned long`/`long long`/`unsigned long long`（即 `[u]int16_t`、`[u]int64_t`、Hexagon 上的 `long`）；32 位 `int`/`unsigned int` 仍按 R54 用类型化名字（开关也不改变）；字符类与 `void` 仍按 R37 | 与字符类情形同形，库操作用字节视图：`qcp_p_load_HVX_UVector_uint8_t(&v, (const uint8_t*) E)` / `qcp_p_store_HVX_UVector_uint8_t((uint8_t*) E, &v)`（偏移表达式写成 `(const uint8_t*)(sin + 64)`）；库里只需要 `uint8_t` 版合同；结果 JSON 增加 `hvx_typed_uvector: {enabled, view, sites}` | 见下"C 别名论证" | 指向结构体、`double`、向量、`void**`、函数的指针；写入 const 或 volatile 指针；`uint8_t` 在单元里未声明（`R67`）；不加开关：行为与 v1.23.8 相同 |

**C 别名论证（精确表述）：**
1. 一次 `HVX_UVector` 访问是对 `E` 起 128 字节的一次未对齐向量读/写（`vmemu`）；小端下它读到的字节就是被指对象的对象表示（C11 6.2.6.1）。`(const uint8_t*) E` 是对象指针到字符类指针的转换，对齐总是满足（C11 6.3.2.3p7），通过它读写对象的字节在 C11 6.5p7 里本来就是允许的（字符类型）。所以库的字节视图合同 `qcp_p_load/store_HVX_UVector_uint8_t`（128 字节、`uint8_t` 数组）所描述的字节与原访问逐字节相同，只要原访问本身是定义的。
2. **原访问是否在 ISO C 里有定义，不能由标准保证：** `HVX_UVector` 是 GNU 向量类型（`long __attribute__((vector_size(128))) __attribute__((aligned(4)))`），不在 6.5p7 的列表里；对 `uint64_t` 对象经向量类型左值读写，按标准的别名规则并不被允许。固定的 `hexagon_types.h`（`ziglang/lib/include/hexagon_types.h` 第 1196 行起）里 **`HVX_UVector`（`HEXAGON_UVect1024`/`HEXAGON_UVect512`）没有 `may_alias` 属性**（只有 `HEXAGON_Vect64`、`Q6Vect64` 有）。
3. **固定编译器的实际行为（证据 `scripts/alias_probe.py`，`probe/alias/`）：** zig clang 20.1.2、hexagon、`-O2 -fstrict-aliasing`：`uint64_t f(uint64_t* p, uint64_t* q, HVX_Vector v) { x = *p; *(HVX_UVector*)q = v; return x + *p; }` 的 LLVM IR 里向量 store 的 TBAA 标签是 `!{!7, !7, i64 0}`，其中 `!7 = "omnipotent char"`（可别名一切），第二次 `load i64, ptr %0` 没有被消掉；对照函数 `g`（`*q = 7`，`q` 是 `uint32_t*`，TBAA `int`）里第二次读被消掉了。也就是说固定编译器把向量类型的访问当作字符类访问，字节视图在该编译器下成立。这是编译器行为，不是 ISO 保证；换编译器（尤其 gcc 对向量类型的别名处理）时需要重新确认。
4. **对齐：** `aligned(4)` 的 `HVX_UVector` 只要求 4 字节对齐，由调用者保证（`uint64_t*` 本身 8 字节，`uint16_t*` 只有 2 字节，原程序同样如此，R67 不改变也不证明它）。
5. 请把这条登记为建模说明："`HVX_UVector` 访问按字节视图读写被指对象，依赖固定编译器把向量类型访问当作字符类访问（`omnipotent char`），HVX_UVector 无 `may_alias`"。

- **证据：** w36 的冻结目标（`--isa hvx --lp64-view --hvx-typed-uvector`）：不加 `--hvx-typed-uvector` 仍 `VECEXPR … line 44`；加开关 rc=0，128 条改写，字节视图站点 48 处，库操作只有 `qcp_p_load_HVX_UVector_uint8_t` 和 `qcp_p_store_HVX_UVector_uint8_t`（`probe/r67/on/`）。QCP 前端：`scripts/qcp_r67.py`——含同样的构造（`(const uint8_t*) i0`、`i0 = (const uint64_t*) ((uintptr_t) i0 + input_stride)`、`(uint8_t*) o`、库形的调用，替身弱合同）的小单元，QCP 2.1.4 `Successfully finished symbolic execution`。**没有**把完整的 lowered HVX 单元交给 QCP（需要 HVX shim 和库合同），所以"指针转换被接受"只在这个小单元上验证；`i0` 上 `UCharArray` 资源能否对上要看实际合同和 Inv，本规则不涉及。
- **测试：** 正例 1（`uint64_t`/`uint16_t`/`int16_t`/`long long`；offset 表达式；32 位保持类型化名字；JSON 记录与站点数 7）、不加开关 1（仍 `VECEXPR`）、拒绝 6（结构体、`double`、向量、`void**`、const 目标的 store、volatile 的 store）、其他 ISA 加开关被拒绝 3；变异 7 个新增（任意指向类型都接受、不发字节指针转换、store 用 const 转换、对所有 ISA 接受、不加开关也生效、不记录、offset 表达式多一层括号）全部被抓住。`uint8_t` 未声明的检查（`R67`）是防御性的：固定头文件已经带入 `uint8_t`，没有夹具能让它触发。

## v1.23.10：R58 不再因宏展开出来的 `do { S } while (0)` 而整体拒绝（2026-11-23；来源 w36 T18）

版本串 `rvv_ptr_lower 1.23.10`，基线是仓库 v1.23.9。`config.json`、`config-neon-xc.json` 不改；缺省（不加 `--do-while-normalise`）输出与 v1.23.9 逐字节相同。

**真实原因（与 w36 的猜测不同）。** 被拒绝的不是第 40 行那个主文件里的 `do { … } while (block_width != 0);`（它的 `do`、花括号、`while (C);` 都是主文件的普通文本，`edge()`/`span()` 对它给出正确端点），而是同一函数里的另一个 `DoStmt`：第 160 行的 `XNN_UNREACHABLE;`，它在 `common.h` 里展开成 `do { __builtin_unreachable(); } while (0)`（clang 对它的范围端点是 `common.h:214` 的 spelling 位置，expansion 位置是主文件第 160 行）。R58 的 `visit` 对所有 `DoStmt` 一视同仁，对这个宏产物调 `low.span(...)`，R58 用的 `Lowerer` 不带 HVX 配置（`low.hvx` 为假，走"端点必须是普通主文件位置"的分支），于是以 `MACRO: do-while statement needing rewrite is inside a macro expansion or another file` 拒绝整个文件。所以问题不在端点计算，也与体内的 `XNN_FALLTHROUGH`/`XNN_UNPREDICTABLE`/`assert` 无关（这些展开不产生 `DoStmt`；`--isa x86 --preprocessed` 流程里宏已被展开成普通文本，所以不受影响）。

| 规则 | 适用条件 | 效果 | 语义依据 | 不动 / 拒绝 |
|---|---|---|---|---|
| R58（修正） | `DoStmt`，其 `do` 起点或 `)` 终点来自宏展开（不是主文件的普通文本），且条件脱糖（去括号和隐式转换）后是整数字面量 `0` | 不改写，保持原样，也不产生 R58 事件；继续访问子节点（宏参数里写的普通 do-while 仍照常改写） | C11 6.8.5.2：`do S while (0)` 的循环体恰好执行一次，条件为假，没有回边；`continue` 也只是跳到条件求值然后退出。所以它不是 QCP 崩溃所针对的"循环"（崩溃发生在带回边的 do-while 的第二遍符号执行里，w36 的证据：整核里只改写第 40 行的循环、保留 `XNN_UNREACHABLE` 的 `do { … } while (0)` 后，QCP rc=0）。不改写就不引入任何语义变化 | 宏展开产生、条件不是字面量 `0` 的 do-while 仍以 `MACRO` 拒绝：函数式宏 `LOOP(c)`（`c` 为 `n > 0`）、`SPIN`（`while (1)`）、`ZED`（`while (1 - 1)`，不是字面量）、对象式宏 `LOOP`（条件 `n > 0`）。主文件普通文本里的 do-while 规则不变 |

说明：
- 主文件里 `do { S } while (0)` 若是普通文本或函数式宏包装，R39 先把它改成 `{ S }`（体内有 `break`/`continue` 则 R39 拒绝），所以到 R58 的 `while (0)` 宏产物只剩 R39 没有展开的情形（例如对象式宏 `XNN_UNREACHABLE`）；字面量 0 判断复用 R39 的 `_zero_literal`。
- R58 的输出形式不变：`while (1) {` 加 `if (!(C)) break;  /* R58: moved from the do-while condition */`。
- **与 w36 人工补丁的比较**（`scripts/r58_vs_patch.py`，输出 `probe/r58hvx/`）：对冻结目标 `x64-transposec-16x16-reuse-switch-hvx.c`（`--isa hvx --lp64-view --hvx-typed-uvector --do-while-normalise`）：rc=0，131 条改写（不加 R58 为 128，多 3 条 R58 编辑）；R58 相对不加 R58 的输出只引入两处改动（`do {` → `while (1) {`；`} while (block_width != 0);` → `if (!(block_width != 0)) break;  /* R58: moved from the do-while condition */` 加 `}`）。`01-do-while.patch` 应用到不加 R58 的输出上，结果与 w36 的 `patched.lowered.c` 完全相同（sha256 `32f9848b…c1056`）；工具输出与它**不是逐字节相同**：唯一差别是工具那一行带有尾注释 `/* R58: moved from the do-while condition */`（补丁的行末是 `break; `，没有注释），代码记号序列相同。

