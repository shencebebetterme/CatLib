/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:46:59 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Basic

/-! # Change of vertex bases in both directions of the associator

Forward and backward matrices use reciprocal factors. In their products
the change at the intermediate vertex cancels before summing over it.
-/

@[expose] public section
namespace FSymbol
variable {S k : Type*} [CommMonoid k]

/-- The coefficient of the two trees on three equal inputs, each with
that same intermediate label, is independent of the vertex bases. -/
theorem gauge_cube (g : S → S → S → kˣ) (F : S → S → S → S → S → S → k) (i d : S) :
    gauge g F i i i d i i = F i i i d i i := by
  rw [gauge,mul_right_comm (g i i i) (g i i d),mul_inv_cancel,one_mul,
    mul_inv_cancel,Units.val_one,one_mul]

/-- The inverse associator in the basis used by `gauge`. Its arguments
are the right-hand and then the left-hand intermediate label. -/
def gaugeInverse (g : S → S → S → kˣ) (G : S → S → S → S → S → S → k) :
    S → S → S → S → S → S → k :=
  fun a b c d y x => (g b c y * g a y d * (g a b x)⁻¹ * (g x c d)⁻¹ : kˣ) * G a b c d y x

section
variable {K : Type*} [CommSemiring K] [Fintype S] [DecidableEq S]

private theorem diagonal (f g : S → S → K) (a b : S → Kˣ) (p : S → Prop) [DecidablePred p]
    (h : ∀ i j, ∑ t, f i t * g t j = if i = j ∧ p i then 1 else 0) (i j : S) :
    ∑ t, (((a i * (b t)⁻¹ : Kˣ) : K) * f i t) * (((b t * (a j)⁻¹ : Kˣ) : K) * g t j) =
      if i = j ∧ p i then 1 else 0 := by
  have term (t : S) :
      (((a i * (b t)⁻¹ : Kˣ) : K) * f i t) * (((b t * (a j)⁻¹ : Kˣ) : K) * g t j) =
      ((a i * (a j)⁻¹ : Kˣ) : K) * (f i t * g t j) := by
    rw [mul_mul_mul_comm, ← Units.val_mul, mul_assoc, ← mul_assoc (b t)⁻¹,
      inv_mul_cancel, one_mul]
  simp_rw [term, ← Finset.mul_sum, h]
  split
  · rename_i hij
    simp [hij.1]
  · rw [mul_zero]

/-- Every gauge transforms the inverse matrices as well as the forward
matrices, including the zero rows and columns outside the fusion paths. -/
theorem IsInverse.gauge {N : S → S → S → Prop} [∀ i j t, Decidable (N i j t)]
    {F G : S → S → S → S → S → S → K} (h : IsInverse N F G) (g : S → S → S → Kˣ) :
    IsInverse N (FSymbol.gauge g F) (gaugeInverse g G) := by
  constructor
  · intro a b c d
    simpa only [FSymbol.gauge, gaugeInverse, mul_inv, ← mul_assoc] using
      diagonal (F a b c d) (G a b c d) (fun x => g a b x * g x c d)
        (fun y => g b c y * g a y d) (fun x => N a b x ∧ N x c d) (h.1 a b c d)
  · intro a b c d
    simpa only [FSymbol.gauge, gaugeInverse, mul_inv, ← mul_assoc] using
      diagonal (G a b c d) (F a b c d) (fun y => g b c y * g a y d)
        (fun x => g a b x * g x c d) (fun y => N b c y ∧ N a y d) (h.2 a b c d)
end

end FSymbol
