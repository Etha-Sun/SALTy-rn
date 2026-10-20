; Reduced abstraction witness, NOT an original-C/kernel counterexample.
; MemBytes.float_to_int permits every NaN float store to choose any
; uint32 encoding that decodes to NaN, independently of earlier stores.
(set-logic QF_FPBV)
(set-option :produce-models true)
(define-fun decode ((w (_ BitVec 32))) (_ FloatingPoint 8 24)
  ((_ to_fp 8 24) w))
(define-fun nan-half ((w (_ BitVec 32))) (_ BitVec 16)
  (bvor #x7e00 (bvand ((_ extract 31 16) w) #x8000)))
(declare-fun left-store () (_ BitVec 32))
(declare-fun right-store () (_ BitVec 32))
(assert (= left-store #x7fc00000))
(assert (= right-store #xffc00000))
(assert (fp.isNaN (decode left-store)))
(assert (fp.isNaN (decode right-store)))
(assert (= (decode left-store) (decode right-store)))
; Both abs-result words also decode to NaN, so their unsigned comparison
; with 0x7f800000 selects the canonical 0x7e00 branch in both kernels.
(assert (bvugt left-store #x7f800000))
(assert (bvugt right-store #x7f800000))
(assert (distinct (nan-half left-store) (nan-half right-store)))
(check-sat)
(get-value (left-store right-store (nan-half left-store) (nan-half right-store)))
