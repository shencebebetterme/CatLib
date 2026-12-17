/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:00:26 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Coradical
public import CatLib.HopfAlgebra.AssociatedGraded.HopfAlgebra
public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.Radford.PointedGrading

/-! # The coradical filtration of a pointed Hopf algebra is a Hopf filtration

The pointed hypothesis is used precisely in degree zero. In higher degrees,
the coproduct identities and induction suffice.
-/

@[expose] public section
noncomputable section
namespace CatLib.Coradical
open WithConv Coalgebra HopfAlgebra TensorProduct FiniteDual MonoidAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
local notation "D" => WithConv (A →ₗ[k] k)
local notation "J" => Ring.jacobson D
local notation "d" => splitting k A
local notation "F" => SplitGrading.stage (splitting k A)
local notation "ι" => liftGroupLikeBialgHom (R := k) (A := A)

/-- Test stage n against products from J^n and J. -/
theorem mem_stage_of_pair {x : A} {n : ℕ}
    (h : ∀ a ∈ ((J)^n : Ideal D), ∀ b ∈ (J), pair a.ofConv b.ofConv (comul x) = 0) :
    x ∈ (F) n := by
  rw [stage_eq, mem_coalgebraCoradicalFiltration, Submodule.pow_succ]
  intro u hu
  refine Submodule.mul_induction_on hu ?_ ?_
  · intro a ha b hb
    rw [Tannaka.pair_mul]
    exact h a ha b hb
  · intro _ _ ha hb
    simp [ha, hb]

theorem pair_term {a b : D} {n : ℕ} (ha : a ∈ ((J)^n : Ideal D)) (hb : b ∈ (J))
    (x y : A) (h : (∃ m < n, x ∈ (F) m) ∨ y ∈ (F) 0) :
    pair a.ofConv b.ofConv (x ⊗ₜ[k] y) = 0 := by
  rw [pair_tmul]
  rcases h with ⟨m, hm, hx⟩ | hy
  · rw [stage_eq, mem_coalgebraCoradicalFiltration] at hx
    rw [hx a (Ideal.pow_le_pow_right hm ha), zero_mul]
  · rw [stage_eq, mem_coalgebraCoradicalFiltration, Nat.zero_add, Submodule.pow_one] at hy
    rw [hy b hb, mul_zero]

variable (pt : IsPointedCoalgebra k A)
include pt

theorem stage_zero_range :
    (F) 0 = (ι).toLinearMap.range := by
  rw [stage_eq, pt.coradical_zero_eq_span, RadfordBiproduct.range_groupLikeAlgebra]

theorem mul_zero_stage {x y : A} (hx : x ∈ (F) 0) (hy : y ∈ (F) 0) : x*y ∈ (F) 0 := by
  rw [stage_zero_range pt] at hx hy ⊢
  exact (ι).toAlgHom.range.mul_mem hx hy

theorem antipode_zero_stage {x : A} (hx : x ∈ (F) 0) : antipode k x ∈ (F) 0 := by
  rw [stage_eq, pt.coradical_zero_eq_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, rfl⟩ := h
    exact Submodule.subset_span ⟨⟨_, g.2.antipode⟩, rfl⟩
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

/-- The coproduct of each factor has bounded total degree. If the two
right tensorands are both in degree zero, use closure of the group
algebra. Otherwise the product on the left has smaller total degree. -/
theorem mul_stage (i j : ℕ) (x : A) (hx : x ∈ (F) i) (y : A) (hy : y ∈ (F) j) :
    x * y ∈ (F) (i+j) := by
  induction hn : i+j using Nat.strong_induction_on generalizing i j x y with
  | h n ih =>
    apply mem_stage_of_pair
    intro a ha b hb
    rw [Bialgebra.comul_mul]
    refine (d).tensor_stage_induction (d) ((d).comul_filtered i x hx) ?_ ?_ ?_ ?_
    · rintro i₁ i₂ rfl x₁ h₁ x₂ h₂
      refine (d).tensor_stage_induction (d) ((d).comul_filtered j y hy) ?_ ?_ ?_ ?_
      · rintro j₁ j₂ rfl y₁ h₃ y₂ h₄
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        apply pair_term ha hb
        by_cases h : i₁+j₁ < n
        · exact Or.inl ⟨_, h, ih _ h i₁ j₁ x₁ h₁ y₁ h₃ rfl⟩
        · have h₂' : i₂ = 0 := by omega
          have h₄' : j₂ = 0 := by omega
          subst i₂ j₂
          exact Or.inr (mul_zero_stage pt h₂ h₄)
      · simp
      · intro _ _ u v; simp [mul_add, u, v]
      · intro _ _ h; simp [h]
    · simp
    · intro _ _ u v; simp [add_mul, u, v]
    · intro _ _ h; simp [h]

theorem antipode_stage (n : ℕ) (x : A) (hx : x ∈ (F) n) : antipode k x ∈ (F) n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    apply mem_stage_of_pair
    intro a ha b hb
    rw [show comul (R := k) (antipode k x) = _ from
      LinearMap.congr_fun comul_antipode_reverse x, LinearMap.comp_apply, LinearMap.comp_apply]
    refine (d).tensor_stage_induction (d) ((d).comul_filtered n x hx) ?_ ?_ ?_ ?_
    · rintro i j rfl y hy z hz
      change pair _ _ (antipode k z ⊗ₜ[k] antipode k y) = 0
      apply pair_term ha hb
      by_cases h : i = 0
      · subst i; exact Or.inr (antipode_zero_stage pt hy)
      · exact Or.inl ⟨j, by omega, ih j (by omega) z hz⟩
    · simp
    · intro _ _ u v; simp only [map_add, u, v, add_zero]
    · intro _ _ h; simp only [map_smul, h, smul_zero]

theorem filteredAlgebra : (d).IsFilteredAlgebra where
  one := by rw [stage_zero_range pt]; exact (ι).toAlgHom.range.one_mem
  mul := mul_stage pt

theorem filteredAntipode : (d).IsFilteredAntipode where
  antipode_filtered := antipode_stage pt

end CatLib.Coradical
