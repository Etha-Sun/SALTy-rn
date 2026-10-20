; Positive boundary control: two non-NaN binary32 encodings with equal
; native FP values must agree, including the sign of zero and infinity.
(set-logic QF_FPBV)
(define-fun decode ((w (_ BitVec 32))) (_ FloatingPoint 8 24)
  ((_ to_fp 8 24) w))
(declare-fun a () (_ BitVec 32))
(declare-fun b () (_ BitVec 32))
(assert (not (fp.isNaN (decode a))))
(assert (= (decode a) (decode b)))
(assert (distinct a b))
(check-sat)
