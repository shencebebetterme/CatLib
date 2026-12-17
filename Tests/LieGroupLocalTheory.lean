/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:05:08 +08:00
-/
import CatLib.LieTheory.OneParameter
import CatLib.LieTheory.SkewAdjointRealForm
import CatLib.LieTheory.SpecialUnitaryTwo
import CatLib.LieTheory.SurjectiveDifferential

open CatLib.LieTheory
open scoped Matrix Manifold ContDiff TensorProduct

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] (N : Subgroup G) [N.Normal] [DiscreteTopology N] :
    N ≤ Subgroup.center G := discrete_normal_le_center N

example {a b c d : ℂ} (h : !![a, b; c, d] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    c = -star b ∧ d = star a := ⟨(suTwo_mem_iff.mp h).1, (suTwo_mem_iff.mp h).2.1⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
noncomputable example :
    (ℂ ⊗[ℝ] skewAdjointLie (A := Matrix (Fin 2) (Fin 2) ℂ)) ≃ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  complexifySkewAdjointEquiv

example (χ : AddCircle (1 : ℝ) → ℂ) (h₀ : χ 0 = 1)
    (hm : ∀ a b, χ (a + b) = χ a * χ b)
    (hd : DifferentiableAt ℝ (fun t : ℝ ↦ χ t) 0) :
    ∃ n : ℤ, ∀ t : ℝ, χ t = Complex.exp (t * (n * (2 * Real.pi * Complex.I))) :=
  circle_character_eq_exp_int χ h₀ hm hd

#check openSubgroup_lieGroup
#check surjective_of_surjective_mfderiv_one
