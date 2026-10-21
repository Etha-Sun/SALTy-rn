(define-fun fp.isFinite32 ((x Float32)) Bool (not (or (fp.isInfinite x) (fp.isNaN x))))
(define-fun fp.isIntegral32 ((x Float32)) Bool (or (fp.isZero x) (and (fp.isNormal x) (= x (fp.roundToIntegral RNE x)))))
(define-fun fp.isFinite64 ((x Float64)) Bool (not (or (fp.isInfinite x) (fp.isNaN x))))
(define-fun fp.isIntegral64 ((x Float64)) Bool (or (fp.isZero x) (and (fp.isNormal x) (= x (fp.roundToIntegral RNE x)))))
(define-fun abs1 ((x Int)) Int
  (ite (<= 0 x) x (- x)))
(declare-fun div1 (Int
  Int) Int)
(declare-fun mod1 (Int
  Int) Int)
(declare-fun sqrt1 (Real) Real)
(declare-datatypes ()
  ((sign (Positive) (Negative))))
(define-fun sign_f32 ((f Float32)) sign
  (ite (fp.isNegative f) Negative Positive))
(define-fun P_same_value ((a Float32) (b Float32)) Bool
  (or (fp.eq a b) (and (fp.isNaN a) (fp.isNaN b))))
(define-fun P_same_float ((a Float32) (b Float32)) Bool
  (or
    (and (fp.isNaN a) (fp.isNaN b))
    (and (= (sign_f32 b) (sign_f32 a)) (P_same_value a b))))
(define-fun is_bool ((x Int)) Bool
  (or (= x 0) (= x 1)))
(define-fun is_uint8 ((x Int)) Bool
  (and (<= 0 x) (< x 256)))
(define-fun is_sint8 ((x Int)) Bool
  (and (<= (- 128) x) (< x 128)))
(define-fun is_uint16 ((x Int)) Bool
  (and (<= 0 x) (< x 65536)))
(define-fun is_sint16 ((x Int)) Bool
  (and (<= (- 32768) x) (< x 32768)))
(define-fun is_uint32 ((x Int)) Bool
  (and (<= 0 x) (< x 4294967296)))
(define-fun is_sint32 ((x Int)) Bool
  (and (<= (- 2147483648) x) (< x 2147483648)))
(define-fun is_uint64 ((x Int)) Bool
  (and (<= 0 x) (< x 18446744073709551616)))
(define-fun is_sint64 ((x Int)) Bool
  (and (<= (- 9223372036854775808) x) (< x 9223372036854775808)))
(define-fun is_uint128 ((x Int)) Bool
  (and (<= 0 x) (< x 340282366920938463463374607431768211456)))
(define-fun is_sint128 ((x Int)) Bool
  (and
    (<= (- 170141183460469231731687303715884105728) x)
    (< x 170141183460469231731687303715884105728)))
(declare-fun to_uint8 (Int) Int)
(declare-fun to_sint8 (Int) Int)
(declare-fun to_uint16 (Int) Int)
(declare-fun to_sint16 (Int) Int)
(declare-fun to_uint32 (Int) Int)
(declare-fun to_sint32 (Int) Int)
(declare-fun to_uint64 (Int) Int)
(declare-fun to_sint64 (Int) Int)
(declare-fun to_uint128 (Int) Int)
(declare-fun to_sint128 (Int) Int)
(define-fun wrap16 ((x Int)) Int
  (ite (<= (to_uint16 x) 32767) (to_uint16 x) (- (to_uint16 x) 65536)))
(assert
  (not
  (forall ((i Int) (f Float32))
    (=>
      (<= 0 i)
      (=>
        (<= i 4294967295)
        (=>
          (not (fp.isNaN f))
          (=>
            (is_uint32 i)
            (=>
              (P_same_float ((_ to_fp 8 24) ((_ int2bv 32) i)) f)
              (= (bv2nat (fp.to_ieee_bv f)) i)))))))))
(check-sat-using (then simplify snf simplify solve-eqs fpa2bv simplify smt))
