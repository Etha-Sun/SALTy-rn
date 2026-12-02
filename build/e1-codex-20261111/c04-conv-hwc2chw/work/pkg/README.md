# f32-conv-hwc2chw: original finite summation-order difference

Frozen original NEON A and optimized RVV Bopt differ: the finite C/QEMU witness
produces 0x00000000 versus 0x3f800000 at the selected written pixel. VLEN 128,
256 and 512 are covered. No kernel repair or arithmetic reordering is applied.

The MSG-38 development proof closes the symbolic read/output heap, each actual
16-condition caller entry, the three 30-field comparator units, and the scalar
helper bodies. These are connected to the previously checked original A/B body
VC units. A fresh full package replay is still required; the ledger is partial
until both formal gates have run successfully.

[VEKTO-M-field-distinct] applies only to the originals_differ witness: the two
actual eval_addr_expr field addresses satisfy isvalidptr_float and their
four-byte regions do not overlap. No field offsets are specified. Numerical
buffers are chosen from three disjoint candidate regions; duplicate parameter
cells are merged. A/B's generic contracts and full signed32 mask domain remain
unchanged. [VEKTO-C-018] and the previously approved B readable prefix remain.

Run the complete gate from an empty run directory:

    python3 proof/check.py --jobs 32 --run-dir /absolute/empty/run-directory

A successful complete run returns 0. It regenerates all eight actual C units,
compares their exact goals, recompiles the full source closure with STANDARD
assumption audits, compares contracts and mutants, and reruns the original
C/QEMU and actual helper/copy bodies. This is expected to take over two hours.
The complete gate must then run again from a copy containing only this pkg.
Set VEKTO_REPO_ROOT to the configured repository when the copy is relocated.

For bounded review, --preflight-only reruns executable gates and always returns
partial rc=3. proof/review_new_closure.py recompiles only the new symbolic
witness/helper/comparator dependency closure and also returns partial rc=3.
Neither is a complete formal gate.

All generated artifacts go to run directories. No old compiled proof objects
are shipped. The approved lowering tool and original C files are package-local;
shared intrinsic and QCP dependencies are pinned through the ledger and manifest.
Scalar round_down_po2 and is_po2 are verified at q=4, which the call-site audit
checks for every original A invocation; doz is checked for arbitrary arguments.
