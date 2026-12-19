/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:24:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GeneratorCharacter
public import CatLib.Modular.PositiveTwist
public import CatLib.Modular.FormalCodegree
public import CatLib.FusionCategory.Dimension.CharacterEquality
public import CatLib.FusionCategory.Pointed.Rank

/-! # Modular character centers and invertible labels -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular ℂ)
set_option backward.isDefEq.respectTransparency false
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ j : L, ‖d j‖ ^ 2
local notation "F" => (fun i : L => fusionFPDim ℂ (SimpleClass.rep i))
local notation "v" => (fun i : L => GrothendieckRing.of (SimpleClass.rep i))

include hm

/-- Without a positivity assumption the exact test is equality of the
formal codegree with the global FP dimension. -/
theorem all_peripheral_iff_codegree (i : L) :
    (∀ j : L, ‖hopfLinkCharacter r i (v j)‖ = F j) ↔
      D / ‖d i‖ ^ 2 = ∑ j : L, (F j)^2 := by
  have bd (j : L) : ‖hopfLinkCharacter r i (v j)‖ ≤ F j := by
    have h (l : L) : 0 < fusionFPCharacter ℂ (GrothendieckRing.of l.rep) := by
      rw [fusionFPCharacter_of]; exact fusionFPDim_rep_pos ℂ _
    simpa only [fusionFPCharacter_of] using norm_character_le_positive
      (hopfLinkCharacter r i) (fusionFPCharacter ℂ) h j.rep
  have e : D / ‖d i‖^2 = ∑ j : L, ‖hopfLinkCharacter r i (v j)‖^2 := by
    apply Complex.ofReal_injective
    rw [modular_codegree r hm,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rw [e,Finset.sum_eq_sum_iff_of_le (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (bd j) 2)]
  simp [sq_eq_sq₀ (norm_nonneg _) (fusionFPDim_rep_pos ℂ _).le]

/-- Burciu (6.5) for a positive modular ribbon structure. -/
theorem all_peripheral_iff_invertible (pos : PositiveRibbon r) (i : L) :
    (∀ j : L, ‖hopfLinkCharacter r i (v j)‖ = F j) ↔ IsTensorInvertible i.rep := by
  have dim (j : L) : ‖d j‖ = F j := by
    rw [pos j,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (fusionFPDim_rep_pos ℂ j)]
  have nz : 0 < ∑ j : L, (F j)^2 :=
    Finset.sum_pos (fun j _ => pow_pos (fusionFPDim_rep_pos ℂ j) _) ⟨i,Finset.mem_univ i⟩
  rw [all_peripheral_iff_codegree r hm]
  simp only [dim]
  rw [div_eq_iff (pow_pos (fusionFPDim_rep_pos ℂ i) 2).ne']
  constructor
  · intro e
    apply tensorInvertible_of_fusionFPDim_sq ℂ i
    exact mul_left_cancel₀ nz.ne' (e.symm.trans (mul_one _).symm)
  intro inv
  rw [fusionFPDim_rep_of_invertible ℂ i inv,one_pow,mul_one]

/-- Burciu, Corollary 6.3. A single simple tensor generator tests all
labels, so its character center consists exactly of the invertibles. -/
theorem generator_peripheral_iff_invertible (pos : PositiveRibbon r)
    {X : C} [Simple X] (gen : IsTensorGenerator X) (i : L) :
    ‖hopfLinkCharacter r i (GrothendieckRing.of X)‖ = fusionFPDim ℂ X ↔
      IsTensorInvertible i.rep :=
  (gen.character_norm_iff ℂ _).trans (all_peripheral_iff_invertible r hm pos i)
end CatLib.FusionCenter
