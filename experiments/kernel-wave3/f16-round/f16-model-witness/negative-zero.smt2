(set-logic QF_FP)
(define-fun x () (_ FloatingPoint 8 24) (_ -zero 8 24))
(define-fun r () (_ FloatingPoint 8 24) (_ -zero 8 24))
; Frozen finite fabsf postconditions for x = negative zero.
(assert (not (fp.isNaN r)))
(assert (not (fp.isInfinite r)))
(assert (fp.geq r (_ +zero 8 24)))
(assert (or (fp.eq r x) (fp.eq r (fp.neg x))))
; Strict positive-zero postcondition fails.
(assert (not (= r (_ +zero 8 24))))
(check-sat)
