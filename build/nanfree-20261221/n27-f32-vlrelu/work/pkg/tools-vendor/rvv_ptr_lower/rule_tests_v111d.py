# v1.11 fixtures: R37 (HVX vector store `*((VT *)p) = v;`). Exec'd by rule_tests.py after rule_tests_v111c.py; uses `case`, `ev`,
# `code_only`, `re`, `HVX_HEAD`.

R37_POS = HVX_HEAD + """void f(const uint8_t* in, uint8_t* out, void* vp) {
  HVX_Vector a = *((const HVX_UVector*) in);
  HVX_Vector b = Q6_Vb_vadd_VbVb(a, a);
  *((HVX_UVector*) out) = b;
  *((HVX_Vector*) vp) = Q6_Vb_vadd_VbVb(a, b);
  uint8_t tail[128] __attribute__((aligned(128)));
  *((HVX_Vector*) tail) = a;
  *((HVX_UVector*) (out + 128)) = b;
}
"""


def r34_ops_ok(js):
    ops = {r["ptr_op"]: r for r in js["ptr_ops"]}
    sub = {k: v for k, v in ops.items() if v.get("kind") == "store"}
    hdr = L.gen_header(sub, [], "hvx")
    proto = L.gen_prototypes(sub, [], "hvx")
    return (sorted(sub) == ["qcp_p_store_HVX_UVector_uint8_t", "qcp_p_store_HVX_Vector_uint8_t", "qcp_p_store_HVX_Vector_void"] and
            "#define qcp_p_store_HVX_UVector_uint8_t(qcp_a0, qcp_a1) (*((HVX_UVector *)(qcp_a0)) = *(qcp_a1))" in hdr and
            "#define qcp_p_store_HVX_Vector_void(qcp_a0, qcp_a1) (*((HVX_Vector *)(qcp_a0)) = *(qcp_a1))" in hdr and
            "void qcp_p_store_HVX_Vector_uint8_t(unsigned char * qcp_a0, const HVX_Vector *qcp_a1);" in proto and
            "void qcp_p_store_HVX_Vector_void(void * qcp_a0, const HVX_Vector *qcp_a1);" in proto)


def r34_pos_check(t, rw, js):
    c = code_only(t)
    if not r34_ops_ok(js):
        return False
    e = ev(rw, "R37")
    return (len(e) == 4 and "qcp_p_store_HVX_UVector_uint8_t(out, &b);" in c and
            re.search(r"HVX_Vector (qcpv_t\d+);\s*qcp_p_Q6_Vb_vadd_VbVb\(&\1, &a, &b\);\s*qcp_p_store_HVX_Vector_void\(vp, &\1\);", c) and
            "qcp_p_store_HVX_Vector_uint8_t(tail, &a);" in c and
            re.search(r"qcp_p_store_HVX_UVector_uint8_t\(\(?out \+ 128\)?, &b\);", c) and
            not re.search(r"\*\s*\(\s*\(?HVX_\w*Vector\s*\*\)", c.replace("*((const HVX_UVector*)", "")) and
            "(qcp_a0)" not in c)


case("R37 positive (hvx): a vector store through a (U)Vector pointer cast of a char-class/void pointer, an array and an offset pointer; the value "
     "is a variable or an intrinsic call (lifted to a temporary first)", R37_POS, "ok", r34_pos_check, pre=False, isa="hvx")

R37_NEG = [
    ("store through a pointer to const", "const uint8_t* cp = out;\n  *((HVX_UVector*) cp) = b;"),
    ("store through an int16 pointer (the pointee must be a char class, void or, since v1.22 (R54), uint32_t/int/float)", "int16_t* ip = (int16_t*) out;\n  *((HVX_UVector*) ip) = b;"),
    ("side effect in the address", "*((HVX_UVector*) out++) = b;"),
    ("vector code in the address", "*((HVX_UVector*) (out + *(int8_t*) &b)) = a;"),
    ("the stored value is a conditional expression, not an operand", "*((HVX_UVector*) out) = in[0] ? a : b;"),
    ("store to a vector lvalue that is not a vector-pointer dereference", "HVX_Vector arr[2];\n  arr[1] = b;"),
]
for _i, (_name, _stmt) in enumerate(R37_NEG):
    case(f"R37 rejected (hvx) {_i:02d}: {_name}",
         HVX_HEAD + "void f(const uint8_t* in, uint8_t* out) {\n  HVX_Vector a = *((const HVX_UVector*) in);\n  HVX_Vector b = Q6_Vb_vadd_VbVb(a, a);\n  " + _stmt + "\n}\n",
         "reject:VECEXPR", pre=False, isa="hvx")

case("R37 positive (hvx): the stored value is a vector load (lifted to a temporary load, then stored)",
     HVX_HEAD + "void f(const uint8_t* in, uint8_t* out) {\n  *((HVX_UVector*) out) = *((const HVX_UVector*) in);\n}\n", "ok",
     lambda t, rw: re.search(r"qcp_p_load_HVX_UVector_uint8_t\(&(qcpv_t\d+), in\);\s*qcp_p_store_HVX_UVector_uint8_t\(out, &\1\);", code_only(t)) and len(ev(rw, "R37")) == 1,
     pre=False, isa="hvx")
