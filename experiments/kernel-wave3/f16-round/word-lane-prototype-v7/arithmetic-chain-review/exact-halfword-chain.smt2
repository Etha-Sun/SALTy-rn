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
(define-fun magnitude ((u W32)) W32 (bvand u #x7fffffff))
(define-fun bias ((u W32)) W32
 (let ((b (bvand (bvadd (magnitude u) #x07800000) #x7f800000)))
  (ite (bvult b #x40000000) #x40000000 b)))
(define-fun halfout ((u W32)(f W32)) W16
 (let ((e (bvand ((_ extract 28 13) f) #x7c00))
       (m (bvand ((_ extract 15 0) f) #x0fff))
       (s (bvand ((_ extract 31 16) u) #x8000)))
  (bvor (ite (bvugt (magnitude u) #x7f800000) #x7e00 (bvadd m e)) s)))
(define-fun neon_half ((u W32)) W16
 (halfout u (addw (mulw (mulw (magnitude u) (E (D #x77800000)))
                          (E (D #x08800000))) (bias u))))
(define-fun rvv_half ((u W32)) W16
 (halfout u (addw (muls (muls (magnitude u) (D #x77800000))
                          (D #x08800000)) (bias u))))
(declare-const u W32)
(assert (not (= (neon_half u) (rvv_half u))))
(check-sat)
