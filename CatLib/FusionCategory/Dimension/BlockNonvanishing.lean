/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:26:44 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockGram
public import CatLib.FusionCategory.Dimension.BlockSimpleSupport

/-! # Nonvanishing of a multifusion block dimension (EGNO 7.21.12)

Under every embedding in the complex numbers, the individual squared
norms are positive. A block with at least one simple object therefore
has nonzero categorical dimension.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.BlockMorita

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [MultifusionCategory k C]
    {U V : C} [Simple U] [Simple V] (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

/-- The sum of squared norms in a nonempty block is positive under every
complex embedding of the algebraic part of the ground field. -/
theorem blockDimension_totallyPositive (nonempty : ∃ i : SimpleClass C, block u v i.rep) :
    IsTotallyPositiveAlgebraic (blockDimension k u v) := by
  classical
  let := SimpleClass.fintype k C
  let I := {i : SimpleClass C // block u v i.rep}
  let a (i : I) : algebraicClosure ℚ k := ⟨blockNorm k u v i.1, (blockNorm_totallyPositive k u v i.2).1.choose⟩
  let x := ∑ i : I, a i
  have val : (x : k) = blockDimension k u v := by
    unfold blockDimension
    simp only [x, IntermediateField.coe_sum, a]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) (blockNorm k u v)).symm
  have mem : blockDimension k u v ∈ algebraicClosure ℚ k := val ▸ x.property
  refine ⟨mem, fun σ => ?_⟩
  choose t ht e using fun i : I => (blockNorm_totallyPositive k u v i.2).1.choose_spec σ
  obtain ⟨i,hi⟩ := nonempty
  refine ⟨∑ i : I, t i, Finset.sum_pos (fun j _ => ht j) ⟨⟨i,hi⟩, Finset.mem_univ _⟩, ?_⟩
  rw [show (⟨_, mem⟩ : algebraicClosure ℚ k) = x from Subtype.ext val.symm]
  simp only [x, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => e i

/-- Every nonempty block of a multifusion category in characteristic zero
has nonzero categorical dimension, including the off-diagonal blocks. -/
theorem blockDimension_ne_zero (nonempty : ∃ i : SimpleClass C, block u v i.rep) : blockDimension k u v ≠ 0 := by
  obtain ⟨mem,pos⟩ := blockDimension_totallyPositive k u v nonempty
  let σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨r,hr,eq⟩ := pos σ
  intro z
  have hz : (⟨_,mem⟩ : algebraicClosure ℚ k) = 0 := Subtype.ext z
  rw [hz,map_zero] at eq
  exact (Complex.ofReal_ne_zero.mpr hr.ne') eq.symm

/-- EGNO 7.21.12 for every pair of endpoints in an indecomposable category. -/
theorem blockDimension_ne_zero_of_indecomposable (hc : IsIndecomposableMultitensorCategory C) :
    blockDimension k u v ≠ 0 :=
  blockDimension_ne_zero k u v (exists_simple_in_block k u v hc)

section Complex
variable {D : Type*} [Category* D] [MultifusionCategory ℂ D]
    {A B : D} [Simple A] [Simple B] (a : Retract A (𝟙_ D)) (b : Retract B (𝟙_ D))

/-- Each simple squared norm over the complex numbers is a positive real. -/
theorem blockNorm_positive {i : SimpleClass D} (hi : block a b i.rep) :
    ∃ r : ℝ, 0 < r ∧ blockNorm ℂ a b i = (r : ℂ) :=
  (blockNorm_totallyPositive ℂ a b hi).1.choose_spec (algebraicClosure ℚ ℂ).val

/-- The complex categorical dimension of a nonempty block is a positive real. -/
theorem blockDimension_positive (nonempty : ∃ i : SimpleClass D, block a b i.rep) :
    ∃ r : ℝ, 0 < r ∧ blockDimension ℂ a b = (r : ℂ) :=
  (blockDimension_totallyPositive ℂ a b nonempty).choose_spec (algebraicClosure ℚ ℂ).val

end Complex
end CatLib.BlockMorita

namespace CatLib.FusionCenter
open scoped ComplexOrder
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)

/-- The complex dimension of a fusion category is at least one, with
strict inequality when there is a second simple class. -/
theorem categoricalDimOfIso_one_le :
    1 ≤ categoricalDimOfIso ℂ s ∧ (Nontrivial (SimpleClass C) → 1 < categoricalDimOfIso ℂ s) := by
  obtain ⟨mem,pos⟩ := categoricalDimOfIso_sub_one_totallyNonnegative ℂ s
  obtain ⟨r,hr,strict,eq⟩ := pos (algebraicClosure ℚ ℂ).val
  change categoricalDimOfIso ℂ s - 1 = (r : ℂ) at eq
  constructor
  · apply sub_nonneg.mp
    rw [eq]
    exact ⟨hr, rfl⟩
  · intro h
    apply sub_pos.mp
    rw [eq]
    exact ⟨strict h, rfl⟩

end CatLib.FusionCenter
