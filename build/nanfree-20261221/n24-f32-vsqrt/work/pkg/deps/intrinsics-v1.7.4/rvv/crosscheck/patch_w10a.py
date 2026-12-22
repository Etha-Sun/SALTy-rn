p = 'W10/XC_W10.v'
s = open(p).read()
old = "rewrite of32_bits32. destruct (Binary.Bcompare 24 128 (of32 (Znth j X 0)) s) as [[| |]|]; reflexivity."
new = "rewrite of32_bits32. unfold W10B.of32, of32. destruct (Binary.Bcompare 24 128 (fp32_of_bits (Znth j X 0)) s) as [[| |]|]; reflexivity."
assert old in s
open(p, 'w').write(s.replace(old, new))
