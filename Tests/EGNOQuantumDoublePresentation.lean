/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:29:25 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.Presentation

/-! The two-sided presentation in EGNO §7.14 and its commuting-factor specialization. -/

noncomputable section
open CatLib CatLib.OrderedPresentation
open scoped TensorProduct

universe u v
variable {k A B : Type u} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {E : Type v} [Ring E] [Algebra k E] (r : B → A → A ⊗[k] B)
  (f : A →ₐ[k] E) (g : B →ₐ[k] E)
  (h : ∀ b a, g b * f a = ordered f g (r b a)) (bij : Function.Bijective (ordered f g))

example : Function.Surjective (ordered (left r) (right r)) := ordered_surjective r

example : (OrderedPresentation.Quotient r →ₐ[k] E) ≃
    {p : (A →ₐ[k] E) × (B →ₐ[k] E) // ∀ b a, p.2 b * p.1 a = ordered p.1 p.2 (r b a)} :=
  homEquiv r

example (x : free k A B) : equiv r f g h bij (proj r x) = freeLift f g x :=
  equiv_proj r f g h bij x

include h bij in
example : TwoSidedIdeal.ker (freeLift f g).toRingHom = ideal r := ker_freeLift_eq_ideal r f g h bij

/-- Imposing ordinary commutation recovers the ordinary tensor product algebra. -/
example : OrderedPresentation.Quotient (fun (b : B) (a : A) => a ⊗ₜ[k] b) ≃ₐ[k] A ⊗[k] B := by
  let i : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  have e : ordered i j = LinearMap.id := by
    apply TensorProduct.ext'
    intro a b
    simp [i, j, Algebra.TensorProduct.tmul_mul_tmul]
  apply equiv _ i j
  · intro b a
    simp [i, j, Algebra.TensorProduct.tmul_mul_tmul]
  · rw [e]
    exact Function.bijective_id

#print axioms CatLib.OrderedPresentation.free_induction
#print axioms CatLib.OrderedPresentation.homEquiv
#print axioms CatLib.OrderedPresentation.cross
#print axioms CatLib.OrderedPresentation.ordered_mul_ordered
#print axioms CatLib.OrderedPresentation.ordered_surjective
#print axioms CatLib.OrderedPresentation.equiv
#print axioms CatLib.OrderedPresentation.ker_freeLift_eq_ideal
