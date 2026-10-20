; Diagnostic only: exact native-Z3 FP/BV image, no Int<->BV or memory bridge.
; No hypotheses beyond definitions. Not a Frama-C body proof.
(set-option :produce-models true)
(define-sort F32 () (_ FloatingPoint 8 24))
(define-sort W32 () (_ BitVec 32))
(define-sort W16 () (_ BitVec 16))
(define-fun D ((u W32)) F32 ((_ to_fp 8 24) u))
(define-fun E ((x F32)) W32 (ite (fp.isNaN x) #x7fc00000 (fp.to_ieee_bv x)))
(define-fun mulw ((a W32)(b W32)) W32 (E (fp.mul RNE (D a) (D b))))
(define-fun muls ((a W32)(b F32)) W32 (E (fp.mul RNE (D a) b)))
(define-fun addw ((a W32)(b W32)) W32 (E (fp.add RNE (D a) (D b))))
(define-fun nan_half ((u W32)) W16
 (bvor #x7e00 (bvand ((_ extract 31 16) u) #x8000)))
(declare-const u W32)
(assert (= u #xffc12345))
(assert (not (= (nan_half u) (nan_half (E (D u))))))
(check-sat)
(get-value (u (nan_half u) (nan_half (E (D u)))))
