/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Radix

/-! # Exact checks of trivalent transport

In one block of a double crossing the three legs of the trivalent
vertex transform independently. We first evaluate each leg as a
univariate polynomial. The strides of the variables put the output
coefficients in distinct radix positions. Products are taken in the
integral basis of the field of the connection.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Flat
open AlgebraX5 AlgebraX5.Quad Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {a b c n m l : ℕ}

/-- An integral trivalent block, with a proved uniform bound. -/
structure Block (a b c : ℕ) where
  t : Tensor a b c
  limit : ℕ
  bound : ∀ i j k, (t i j k).Bound limit

/-- The three legs of a single summand in the transport formula.
The first leg uses the inverse crossing, the other two the direct ones. -/
structure Legs (a b c n m l : ℕ) where
  x : Block a 1 n
  y : Block b 1 m
  z : Block c 1 l

def sumPoly (r : ℕ) (x : Fin n → Quad) : Quad :=
  total n fun i => scale (r ^ i.val) (x i)

theorem val_sumPoly (r : ℕ) (x : Fin n → Quad) :
    (sumPoly r x).val = ∑ i, (r : ℂ) ^ i.val * (x i).val := by
  simp only [sumPoly,val_total,val_scale,Nat.cast_pow]

namespace Legs
variable (D : Legs a b c n m l)

def act (T : Block n m l) : Block a b c where
  t i j k := total l fun w => (D.z.t k 0 w).mul (total m fun v =>
    (D.y.t j 0 v).mul (total n fun u => (D.x.t i 0 u).mul (T.t u v w)))
  limit := l * (6*D.z.limit * (m * (6*D.y.limit * (n * (6*D.x.limit * T.limit)))))
  bound i j k := Bound.total fun w => (D.z.bound k 0 w).mul (Bound.total fun v =>
    (D.y.bound j 0 v).mul (Bound.total fun u => (D.x.bound i 0 u).mul (T.bound u v w)))

/-- Evaluate a block using three polynomials. No output tensor is expanded. -/
def eval (r : ℕ) (T : Block n m l) : Quad :=
  total l fun w => (sumPoly (r^(a*b)) (fun k => D.z.t k 0 w)).mul
    (total m fun v => (sumPoly (r^a) (fun j => D.y.t j 0 v)).mul
      (total n fun u => (sumPoly r (fun i => D.x.t i 0 u)).mul (T.t u v w)))

private theorem sums (f : Fin l → Fin m → Fin n → Fin a → Fin b → Fin c → ℂ) :
    (∑ w, ∑ v, ∑ u, ∑ i, ∑ j, ∑ k, f w v u i j k) =
    ∑ i, ∑ j, ∑ k, ∑ w, ∑ v, ∑ u, f w v u i j k := by
  let g (p : Fin l × Fin m × Fin n) (q : Fin a × Fin b × Fin c) :=
    f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2
  simpa only [Fintype.sum_prod_type,g] using
    (show (∑ p, ∑ q, g p q) = ∑ q, ∑ p, g p q from sum_comm)

theorem val_eval (r : ℕ) (T : Block n m l) :
    (D.eval r T).val = (pack r (D.act T).t).val := by
  simp only [eval,val_total,val_mul,val_sumPoly,pack,act,val_scale,Nat.cast_pow,
    mul_sum,sum_mul]
  rw [sums]
  iterate 6 apply sum_congr rfl; intro _ _
  simp only [pow_add,pow_mul]
  ring

end Legs
end CatLib.MoritaClassification.Flat
