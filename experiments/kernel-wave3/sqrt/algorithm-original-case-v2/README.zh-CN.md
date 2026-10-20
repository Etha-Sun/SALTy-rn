# Original-C native comparison CASES candidate

This separate candidate restores the exact original ordinary C sqrt loop; the
extracted comparator actual-C function is absent. It retains only checked ghost
helpers/invariants and adds a checked CASES split on the actual native-F64 compare
term already present in the original sequent. It therefore aims to transfer the
comparator-v2 proof isolation method back to the frozen implementation.

Every generated CASES child and helper/callpre/frame/RTE obligation still needs
checking. Complete IEEE sqrt, real multiplication exactness and final RNE remain
unproved. No original-kernel acceptance is claimed from this diagnostic.
