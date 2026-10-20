(set-logic ALL)
(declare-datatypes ()
  ((sign (Positive) (Negative))))

;; "sign_f32"
(define-fun sign_f32 ((f Float32)) sign
  (ite (fp.isNegative f) Negative Positive))

;; "L_L_fabsf"
(define-fun L_L_fabsf ((x Float32)) Float32
  (ite (fp.isNaN x)
    x
    ((_ to_fp 8 24) RNE (ite (>= (fp.to_real x) 0.0) (fp.to_real x) (- (fp.to_real x))))))

;; "P_same_value"
(define-fun P_same_value ((a Float32) (b Float32)) Bool
  (or (fp.eq a b) (and (fp.isNaN a) (fp.isNaN b))))

;; "P_same_float"
(define-fun P_same_float ((a Float32) (b Float32)) Bool
  (and
    (P_same_value a b)
    (or (= (sign_f32 b) (sign_f32 a)) (and (fp.isNaN a) (fp.isNaN b)))))

(define-fun f () Float32 (_ +oo 8 24))
(assert (= (fp.to_real f) 0.0))
(assert (not (P_same_float (fp.abs f) (L_L_fabsf f))))
(check-sat)
(get-value ((fp.to_real f) (L_L_fabsf f) (fp.abs f)))
