# libm repin for intrinsics v1.6.7

- Base: byte-for-byte copy of published intrinsics-v1.6.6; the source release is preserved.
- Reason: the system glibc update invalidated the active common checker libm pin before tests could run.
- Installed package: libc6:amd64 2.35-0ubuntu3.18 (dpkg-query -W libc6).
- File: /usr/lib/x86_64-linux-gnu/libm.so.6.
- Old SHA256: 3dd5511ae94785c9f921429b0f2b2f7aabb461b6f0e6de6dfdbef15f24bdfee6.
- New SHA256: 045fdb0436a8fb0d651f039e3444a9cbffc011d379c82b979cebf43571053eca.

Only the active libm pin in ledger-v165.json, its version label, the two
common/check.py release labels and the derived checker hash are updated.
The historical ledger filename and ledger-v164.json remain unchanged.
SHA256SUMS is regenerated to include these changes and this note.
All contracts, models, host bodies, probes, other intrinsic libraries and rule tools are unchanged.

Complete validation command (from the release parent):

```sh
python3 intrinsics-v1.6.7/common/check.py --jobs 32 --run-dir <empty-run-dir>
```

The complete checker rebuilds all four common Coq models, checks both QCP
header configurations, executes every original host body, regenerates all
96 floor differential Coq files plus the helper regression, checks output
mutations and audits theorem assumptions. Each coqc has an outer 300-second
limit and 16-GiB address-space limit; the configured pool has 32 workers.

All seven real-output logs match the preserved pre-upgrade common run
byte-for-byte: floor (27,706 observations), qcp_floor_i64 (27,704),
qcp_floor_u64 (13,944), and original XNNPACK helpers (234).
The floor tests use GCC -O0/-O2 and all four rounding modes. There is no
observed differential result change. Differential evidence does not prove
libm machine-code correctness. Run status, full commands, comparisons and
logs are retained separately in the maintenance workspace and REPORT-v167.md.
