/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:30:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.EtaleDegrees
public import CatLib.FusionCategory.Dimension.Gap
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # The index of the support of a graded étale algebra

For a connected étale algebra the neutral part contains the unit.
Consequently either all supported components are invertible, or the
dimension is at least twice the size of the support.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) (γ : FusionGrading k C G)

theorem degreeSupport_eq_bot_iff :
    ha.degreeSupport γ = ⊥ ↔ γ.component k C 1 A := by
  rw [eq_bot_iff]
  constructor
  · intro h i occ
    exact h ((ha.mem_degreeSupport γ _).mpr ⟨i,occ,rfl⟩)
  · intro h g hg
    obtain ⟨i,occ,rfl⟩ := (ha.mem_degreeSupport γ g).mp hg
    exact h i occ

theorem degreeSupport_eq_top_of_prime (p : (Nat.card G).Prime)
    (h : ¬ γ.component k C 1 A) : ha.degreeSupport γ = ⊤ := by
  let : Fact (Nat.card G).Prime := ⟨p⟩
  exact (ha.degreeSupport γ).eq_bot_or_eq_top_of_prime_card.resolve_left
    ((ha.degreeSupport_eq_bot_iff γ).not.mpr h)

include ha in
theorem neutral_unit_or_two :
    Nonempty ((γ.homogeneousPart 1 A).obj ≅ 𝟙_ C) ∨
      2 ≤ fusionFPDim k (γ.homogeneousPart 1 A).obj := by
  let N := γ.homogeneousPart 1 A
  have u : γ.component k C 1 (𝟙_ C) :=
    (γ.component k C 1).prop_of_iso (fusionUnitClassRepIso k)
      ((γ.component_simple_rep 1 _).mpr γ.degree_unit)
  have p : 0 < Module.finrank k (𝟙_ C ⟶ A) := by rw [ha.2]; exact Nat.one_pos
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp p
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let g := N.lift u f
  have ng : g ≠ 0 := fun z => hf (by rw [← N.lift_ι u f,show N.lift u f = 0 from z,zero_comp])
  let := mono_of_nonzero_from_simple ng
  by_cases iso : IsIso g
  · exact Or.inl ⟨(asIso g).symm⟩
  have gt := fusionFPDim_gap_of_mono k g iso
  rw [fusionFPDim_unit,one_add_one_eq_two] at gt
  exact Or.inr gt

/-- The dimension is either the size of the degree support or at
least twice as large. -/
theorem degreeSupport_gap :
    fusionFPDim k A = Nat.card (ha.degreeSupport γ) ∨
      2 * (Nat.card (ha.degreeSupport γ) : ℝ) ≤ fusionFPDim k A := by
  rw [ha.fpDim_eq_card_mul_neutral γ]
  rcases ha.neutral_unit_or_two γ with ⟨⟨e⟩⟩ | gt
  · left
    rw [fusionFPDim_iso k e,fusionFPDim_unit,mul_one]
  · right
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left gt (Nat.cast_nonneg _)

theorem degreeSupport_card_eq_iff :
    (Nat.card (ha.degreeSupport γ) : ℝ) = fusionFPDim k A ↔
      Nonempty ((γ.homogeneousPart 1 A).obj ≅ 𝟙_ C) := by
  let := ha.degreeSupport_finite γ
  have p : (Nat.card (ha.degreeSupport γ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [ha.fpDim_eq_card_mul_neutral γ,eq_comm,mul_eq_left₀ p]
  constructor
  · intro e
    exact (ha.neutral_unit_or_two γ).resolve_right (by rw [e]; norm_num)
  · rintro ⟨e⟩
    rw [fusionFPDim_iso k e,fusionFPDim_unit]

theorem invertible_homogeneousPart_iff (g : G) (hg : g ∈ ha.degreeSupport γ) :
    IsTensorInvertible (γ.homogeneousPart g A).obj ↔
      (Nat.card (ha.degreeSupport γ) : ℝ) = fusionFPDim k A := by
  let := ha.degreeSupport_finite γ
  let := AdmitsFusion.ofExisting k C
  have p : (Nat.card (ha.degreeSupport γ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [TensorCategory.FrobeniusPerron.isInvertible_iff_FPdim_eq_one k]
  change fusionFPDim k _ = 1 ↔ _
  rw [ha.homogeneousPart_fpDim γ g,ite_eq_left hg,ha.fpDim_eq_card_mul_neutral γ,
    eq_comm (a := (Nat.card (ha.degreeSupport γ) : ℝ)),mul_eq_left₀ p]

end CatLib.IsConnectedEtaleAlgebraObject
