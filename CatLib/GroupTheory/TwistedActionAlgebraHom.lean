/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:25:38 +08:00
-/
module

public import CatLib.GroupTheory.TwistedActionAlgebra

/-! # Maps out of a twisted action groupoid algebra

An assignment of operators to arrows extends to an algebra homomorphism
when it respects twisted composition and the sum of the identity arrows.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedActionAlgebra
open scoped BigOperators Classical
variable {X G k B : Type*} [Group G] [Field k] [Semiring B] [Algebra k B]
  [Fintype X] [Fintype G] {ρ : G →* Equiv.Perm X} {θ : X → G → G → kˣ}
  (h : IsActionGroupoidCocycle ρ θ)
  (T : X × G → B) (unit : ∑ s : X, T (s,1) = 1)
  (mul : ∀ a b : X × G, T a * T b = if ρ a.2⁻¹ a.1 = b.1 then
    (θ a.1 a.2 b.2 : k) • T (a.1,a.2*b.2) else 0)

include unit mul
/-- The unique linear extension [s,x] ↦ T(s,x) is multiplicative if the T(s,x)
obey the twisted composition law and ∑_s T(s,1) = 1. -/
def lift : algebra ρ θ h →ₐ[k] B := by
  let b := basis ρ θ h
  let f := b.constr k T
  have fb (i) : f (b i) = T i := b.constr_basis k T i
  refine AlgHom.ofLinearMap f ?_ ?_
  · rw [← sum_basis_one ρ θ h, map_sum]
    exact (Finset.sum_congr rfl (fun i _ => fb (i,1))).trans unit
  · have hm (i j) : f (b i * b j) = f (b i) * f (b j) := by
      rw [fb, fb, mul, basis_mul]
      split
      · rw [map_smul]
        exact congrArg (_ • ·) (fb _)
      · exact map_zero f
    intro x y
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, hm]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]

/-- On the arrow basis, the extension evaluates to the specified element T(s,x). -/
@[simp] theorem lift_basis (i : X × G) : lift h T unit mul (basis ρ θ h i) = T i :=
  (basis ρ θ h).constr_basis k T i

end CatLib.TwistedActionAlgebra
