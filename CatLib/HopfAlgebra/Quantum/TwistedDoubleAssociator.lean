/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:32:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistedDoubleCoproduct
public import CatLib.LinearAlgebra.IdempotentDiagonal
public import Mathlib.Algebra.Group.Pi.Units

/-! # The associator of the twisted double

In the convention (id ⊗ Δ)Δ = Φ ((Δ ⊗ id)Δ) Φ⁻¹, the eigenvalue of Φ on
fluxes (a,b,c) is ω(a,b,c)⁻¹. This convention agrees with CatLib's
`QuasiBialgebra`. See Witherspoon, *The representation ring of the twisted
quantum double of a finite group*, §1, with the two sides interchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open TensorProduct
open scoped BigOperators Classical
variable {G k : Type*} [Group G] [Fintype G] [Field k] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "D" => Algebra h n
local notation "E" => basis h n
local notation "T₃" => D ⊗[k] (D ⊗[k] D)
local notation "γ" => conjugationCochain ω

/-- The flux projections p_g = E(g,1) are a complete orthogonal family in the double. -/
theorem projections : CompleteOrthogonalIdempotents (fun g : G => E (g,1)) := by
  refine ⟨OrthogonalIdempotents.iff_mul_eq.mpr ?_, sum_basis_one h n⟩
  intro g t
  simp [basis_mul, doubleTheta, n.middle, n.left]

/-- The left flux of the arrow E(a,x) is a. -/
theorem projection_mul_basis (i a x : G) : E (i,1) * E (a,x) = if i = a then E (a,x) else 0 := by
  rw [basis_mul]
  by_cases e : i = a <;> simp [e, doubleTheta, n.middle, n.left]

/-- The right flux of the arrow E(a,x) is x⁻¹ax. -/
theorem basis_mul_projection (a x i : G) : E (a,x) * E (i,1) =
    if i = rightConjugation x a then E (a,x) else 0 := by
  rw [basis_mul]
  simp [doubleTheta, n.middle, n.right, eq_comm]

/-- The homogeneous triple E(a,x) ⊗ E(b,x) ⊗ E(c,x) has simultaneous label x. -/
def tripleArrow (s : G × G × G) (x : G) : T₃ :=
  E (s.1,x) ⊗ₜ[k] (E (s.2.1,x) ⊗ₜ[k] E (s.2.2,x))

/-- The triple projections p_a ⊗ p_b ⊗ p_c resolve the unit of the tensor cube. -/
theorem tripleProjections : CompleteOrthogonalIdempotents (fun s => tripleArrow h n s 1) :=
  (projections h n).tensor ((projections h n).tensor (k := k) (projections h n))

/-- Φ acts by ω(a,b,c)⁻¹ on the joint flux (a,b,c). Its inverse acts by ω(a,b,c). -/
def associator : T₃ˣ :=
  Units.map ((tripleProjections h n).diagonal (k := k)).toMonoidHom
    (MulEquiv.piUnits.symm (fun s : G × G × G => (ω s.1 s.2.1 s.2.2)⁻¹))

/-- The diagonal expansion Φ = ∑ ω(a,b,c)⁻¹ p_a ⊗ p_b ⊗ p_c. -/
theorem associator_val : (associator h n).val = (tripleProjections h n).diagonal
    (fun s : G × G × G => (↑((ω s.1 s.2.1 s.2.2)⁻¹) : k)) := rfl

/-- The diagonal expansion of Φ⁻¹ has coefficients ω(a,b,c). -/
theorem associator_inv_val : ((associator h n)⁻¹).val = (tripleProjections h n).diagonal
    (fun s : G × G × G => (↑(ω s.1 s.2.1 s.2.2) : k)) := rfl

/-- Multiplying by Φ on the left reads the three target fluxes of the arrow. -/
theorem associator_mul_triple (a b c x : G) : (associator h n).val * tripleArrow h n (a,b,c) x =
    (↑((ω a b c)⁻¹) : k) • tripleArrow h n (a,b,c) x := by
  rw [associator_val]
  apply (tripleProjections h n).diagonal_mul _ _ (a,b,c)
  rintro ⟨i,j,l⟩
  by_cases hi : i = a <;> by_cases hj : j = b <;> by_cases hl : l = c <;>
    simp [tripleArrow, Algebra.TensorProduct.tmul_mul_tmul, projection_mul_basis, hi,hj,hl]

/-- Multiplying by Φ⁻¹ on the right reads the conjugated source fluxes. -/
theorem triple_mul_associator_inv (a b c x : G) :
    tripleArrow h n (a,b,c) x * ((associator h n)⁻¹).val =
    (↑(ω (rightConjugation x a) (rightConjugation x b) (rightConjugation x c)) : k) •
      tripleArrow h n (a,b,c) x := by
  rw [associator_inv_val]
  apply (tripleProjections h n).mul_diagonal _ (rightConjugation x a, rightConjugation x b,
    rightConjugation x c)
  rintro ⟨i,j,l⟩
  simp only [tripleArrow, Algebra.TensorProduct.tmul_mul_tmul, basis_mul_projection, Prod.mk.injEq]
  split_ifs <;> simp_all

-- Reindex the first bracketing ((ab)c) by a,b in the same order as a(bc).
private theorem sum_factorizations {V : Type*} [AddCommMonoid V] (F : G → G → G → V) (g : G) :
    ∑ d : G, ∑ a : G, F a (a⁻¹*d) (d⁻¹*g) =
      ∑ a : G, ∑ b : G, F a b (b⁻¹*(a⁻¹*g)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun d => F a (a⁻¹*d) (d⁻¹*g))]
  simp [mul_assoc]

private theorem iterated_last (g x : G) :
    (coproduct h n).toLinearMap.lTensor D (coproduct h n (E (g,x))) =
    ∑ a : G, ∑ b : G, let c := b⁻¹*(a⁻¹*g)
      ((γ x a (b*c) * γ x b c : kˣ) : k) • tripleArrow h n (a,b,c) x := by
  rw [coproduct_basis]
  simp only [map_sum, map_smul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, coproduct_basis,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum, smul_smul,
    mul_inv_cancel_left, Units.val_mul, tripleArrow]

private theorem iterated_first (g x : G) :
    TensorProduct.assoc k D D D ((coproduct h n).toLinearMap.rTensor D (coproduct h n (E (g,x)))) =
    ∑ a : G, ∑ b : G, let c := b⁻¹*(a⁻¹*g)
      ((γ x (a*b) c * γ x a b : kˣ) : k) • tripleArrow h n (a,b,c) x := by
  rw [← sum_factorizations (fun a b c =>
    ((γ x (a*b) c * γ x a b : kˣ) : k) • tripleArrow h n (a,b,c) x), coproduct_basis]
  simp only [map_sum, map_smul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, coproduct_basis,
    TensorProduct.sum_tmul, TensorProduct.smul_tmul', Finset.smul_sum, smul_smul, TensorProduct.assoc_tmul,
    mul_inv_cancel_left, Units.val_mul, tripleArrow]

private theorem quasi_coassoc_basis (g x : G) :
    (coproduct h n).toLinearMap.lTensor D (coproduct h n (E (g,x))) =
    (associator h n).val *
      TensorProduct.assoc k D D D ((coproduct h n).toLinearMap.rTensor D (coproduct h n (E (g,x)))) *
      ((associator h n)⁻¹).val := by
  rw [iterated_first, iterated_last]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    associator_mul_triple, triple_mul_associator_inv, smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  let c := b⁻¹*(a⁻¹*g)
  have coeff := conjugationCochain_gauge h x a b c
  simp only [associatorCoboundary] at coeff
  have eq : γ x a (b*c) * γ x b c =
      (γ x (a*b) c * γ x a b) * (ω a b c)⁻¹ *
        ω (rightConjugation x a) (rightConjugation x b) (rightConjugation x c) := by
    rw [coeff, mul_assoc _ (ω a b c)⁻¹ _, inv_mul_cancel_left, mul_comm _ (_ / _), div_mul_cancel]
    exact mul_comm _ _
  exact congrArg (fun t : k => t • tripleArrow h n (a,b,c) x)
    (by simpa only [Units.val_mul, mul_assoc] using congrArg Units.val eq)

/-- Quasi-coassociativity (id ⊗ Δ)Δ(z) = Φ ((Δ ⊗ id)Δ(z)) Φ⁻¹ holds for every z. -/
theorem quasi_coassoc (z : D) :
    (coproduct h n).toLinearMap.lTensor D (coproduct h n z) = (associator h n).val *
      TensorProduct.assoc k D D D ((coproduct h n).toLinearMap.rTensor D (coproduct h n z)) *
      ((associator h n)⁻¹).val := by
  rw [← (basis h n).sum_repr z]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  apply Finset.sum_congr rfl
  rintro ⟨g,x⟩ _
  exact congrArg (_ • ·) (quasi_coassoc_basis h n g x)

end CatLib.TwistedDouble
