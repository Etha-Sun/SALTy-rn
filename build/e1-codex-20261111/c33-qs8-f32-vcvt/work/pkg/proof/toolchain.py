from paths import QCP,TOOLS
from pathlib import Path
import shutil,sys

def external_tools():
 return {
 'zig':TOOLS/'ziglang/zig',
 'qemu-aarch64':TOOLS/'qemu-aarch64-static',
 'qemu-riscv64':TOOLS/'qemu-riscv64-static',
 'qemu11-aarch64':TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',
 'qemu11-riscv64':TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64',
 'qcp':QCP/'runtime/bin/qcp',
 'StrategyCheck':QCP/'QCP-V2.1.4/linux-binary/StrategyCheck',
 'coqc':QCP/'coq-8.20.1/bin/coqc',
 'coq-flags':QCP/'runtime/coq-flags.json',
 'env-exec':QCP/'env-exec.sh',
 'qcp-env':QCP/'runtime/bin/qcp-env',
 'gcc':Path(shutil.which('gcc')).resolve(),
 'python':Path(sys.executable).resolve(),
 'timeout':Path(shutil.which('timeout')).resolve(),
 'prlimit':Path(shutil.which('prlimit')).resolve(),
 }
