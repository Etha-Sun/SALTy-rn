保留v1实际484/491及OOM负控，另开本版；原kernel/spec普通C与v1逐字相同。仅三个私有fixedscale合同用\eq_float直接对应C的fp.eq，避免fp.to_real桥；两vectorchain后置用受检查Wp.unfold展开ar_chain定义再SMT。不加axiom/未证helper/公开前置，不改固定3500model。

先run_four.py /tmp/FRESH four01检查原4pending所在77义务，成功仍须run_vector_float.py /tmp/FRESH full01复验全部491目标/47函数。仍30s/1024MiB、WP64、depth32、行政600，不增加预算；未开始真实solver。负控失败attempt/模型一致性观测界限继承v1，不能由raw汇总scopeaccepted独自判断。

four01真实75/77（126.593s），vdup16/16及RVVmul20/20闭，剩两vectorchain ensures timeout；pins不变/errors空。没有把本scope75当全部491 closure，后续独立v3用checked点式ghostcompose解决剩连接。
