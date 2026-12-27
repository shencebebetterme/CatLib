/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, GroupAlgebra/BaseChange.
-/
module

public import CatLib.GroupTheory.GroupAlgebra.DimensionSeparation
public import CatLib.RingTheory.GradedCompletion

@[expose] public section

open MonoidAlgebra

namespace CatLib.GroupAlgebra

section Completion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜] {G : Type*} [Group G]

open GradedCompletion

/-- The linear extension of a multiplicative map is multiplicative. -/
lemma lin_mul (f : G →* GradedCompletion 𝒜) (x y : MonoidAlgebra R G) :
    lin R f (x * y) = lin R f x * lin R f y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    | single h b =>
      rw [single_mul_single, lin_single, lin_single, lin_single, map_mul, smul_mul_smul_comm]

/-- The constant term of the linear extension of a map whose values have constant term `1` is
the augmentation. -/
lemma component_zero_lin (f : G → GradedCompletion 𝒜) (hf : ∀ g, component 𝒜 0 (f g) = 1)
    (x : MonoidAlgebra R G) : component 𝒜 0 (lin R f x) = algebraMap R A (aug R G x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single g a =>
    rw [lin_single, map_smul, hf, aug_single, Algebra.algebraMap_eq_smul_one]

/-- The linear extension of a multiplicative map whose values have constant term `1` carries the
`n`-th power of the augmentation ideal into the series without terms of degree less than `n`. -/
theorem lin_mem_degreeGE (f : G →* GradedCompletion 𝒜) (hf : ∀ g, component 𝒜 0 (f g) = 1)
    {n : ℕ} {x : MonoidAlgebra R G} (hx : x ∈ augPow R G n) : lin R f x ∈ degreeGE 𝒜 n := by
  induction n generalizing x with
  | zero =>
    rw [degreeGE_zero]
    exact Submodule.mem_top
  | succ n ih =>
    rw [augPow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have ha' : lin R f a ∈ degreeGE 𝒜 1 := by
        rw [mem_degreeGE]
        intro d hd
        have hd0 : d = 0 := by omega
        rw [hd0, component_zero_lin f hf, mem_augSub.1 ha, map_zero]
      have h := mul_mem_degreeGE ha' (ih hb)
      rwa [lin_mul, add_comm]
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb

end Completion

end CatLib.GroupAlgebra
