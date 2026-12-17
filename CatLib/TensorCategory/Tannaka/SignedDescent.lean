/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:05:49 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.SignedReduction
public import CatLib.AlgebraicGeometry.CharacterDescent

/-! # Character descent for signed coefficients

Passing to the commutative quotient by the sandwich ideal preserves
nilpotence. We can therefore apply affine character descent to finite
stages of signed coefficient algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open scoped IsMulCommutative
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [Nontrivial A]

theorem nontrivial_reduction (A : Type*) [Ring A] [Nontrivial A] :
    Nontrivial (A ⧸ sandwichIdeal A) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro h
  obtain ⟨n,e⟩ := nilpotent_of_mem_sandwichIdeal
    ((Ideal.eq_top_iff_one _).mp h)
  exact one_ne_zero ((one_pow n).symm.trans e)

namespace SignedCoefficients
variable [NeZero (2 : k)] [IsAlgClosed k] (c : SignedCoefficients A)
include c

/-- Every finite type subalgebra has a character, regardless of the
number of generators of the full algebra. -/
theorem character_on_stage (B : Subalgebra k A) [Algebra.FiniteType k B] :
    Nonempty (B →ₐ[k] k) := by
  let := c.commutative_reduction (k := k)
  let := nontrivial_reduction A
  exact Affine.exists_character_of_finite (Ideal.Quotient.mkₐ k (sandwichIdeal A)) B

/-- Character lifting for a pair of stages with compatible translations. -/
theorem lift {B T : Subalgebra k A} [Algebra.FiniteType k B] [Algebra.FiniteType k T]
    (i : B ≤ T) (x : B →ₐ[k] k) (L : B ≃ₐ[k] B)
    (translate : ∀ y : T →ₐ[k] k, ∃ (R : T ≃ₐ[k] T) (r : B ≃ₐ[k] B),
      (∀ a, R (Subalgebra.inclusion i a) = Subalgebra.inclusion i (r a)) ∧
      (∀ a, y (Subalgebra.inclusion i (L a)) = x (r a))) :
    ∃ z : T →ₐ[k] k, z.comp (Subalgebra.inclusion i) = x := by
  let := c.commutative_reduction (k := k)
  let := nontrivial_reduction A
  exact Affine.lift_character (Ideal.Quotient.mkₐ k (sandwichIdeal A))
    (fun _ h => nilpotent_of_mem_sandwichIdeal (Ideal.Quotient.eq_zero_iff_mem.mp h))
    i x L translate

/-- Glue characters of finite stages when restrictions are surjective. -/
theorem character_of_stages {ι : Type*} [Nonempty ι]
    (S : Finset ι → Subalgebra k A) (mono : Monotone S)
    (generate : ∀ s D, s.Nonempty → (∀ i ∈ s, S {i} ≤ D) → S s ≤ D)
    (cover : ∀ a, ∃ s, a ∈ S s) (finite : ∀ s, Algebra.FiniteType k (S s))
    (extend : ∀ {s t} (h : s ⊆ t) (x : S s →ₐ[k] k),
      ∃ y : S t →ₐ[k] k, y.comp (Subalgebra.inclusion (mono h)) = x) :
    Nonempty (A →ₐ[k] k) := by
  let := c.commutative_reduction (k := k)
  let := nontrivial_reduction A
  exact Affine.character_of_stages (Ideal.Quotient.mkₐ k (sandwichIdeal A))
    (Ideal.Quotient.mkₐ_surjective k _)
    (fun _ h => nilpotent_of_mem_sandwichIdeal (Ideal.Quotient.eq_zero_iff_mem.mp h))
    S mono generate cover finite extend

end SignedCoefficients
end CatLib.Tannaka
