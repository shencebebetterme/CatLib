/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:40:53 +08:00
-/
module

public import CatLib.FusionRing.NearIntegral.Characters
public import CatLib.FusionCategory.Grading.GeneratorIndex
public import CatLib.FusionCategory.Dimension.Subcategory

/-! # A fusion subcategory missing one simple class

Categorical form of Dong and Schopieray, arXiv:2407.15955, §3.
The exceptional object generates by powers of degree at most two.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C]
local notation "L" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) k

/-- There is a full fusion subcategory missing just ρ. -/
def IsNearIntegralAt (ρ : L) : Prop :=
  ∃ S : ClosedSimpleClasses k C, ∀ i, S.mem i ↔ i ≠ ρ

variable [Fintype (SimpleClass C)]

theorem isNearIntegralAt_iff_basedRing (ρ : L) :
    IsNearIntegralAt k ρ ↔ (B).IsNearIntegralAt ρ := by
  constructor
  · rintro ⟨S,mem⟩
    refine ⟨fun e => (mem _).mp S.unit ((fusionClassBasis k).injective
      ((fusionClassBasis_unit k).trans e.symm)), ?_, ?_⟩
    · by_contra ne
      have m := S.dual _ ((mem _).mpr ne)
      exact (mem _).mp m (fusionDualClass_involutive k ρ)
    · intro i j hi hj
      change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) ρ = 0
      rw [fusionClassBasis_mul_coeff, Int.natCast_eq_zero]
      by_contra nz
      exact (mem ρ).mp (S.mul i j ρ ((mem i).mpr hi) ((mem j).mpr hj) nz) rfl
  · intro h
    refine ⟨ClosedSimpleClasses.ofTensorClosed k (fun i => i ≠ ρ)
      (fun e => h.nonunit (e ▸ fusionClassBasis_unit k)) ?_, fun _ => Iff.rfl⟩
    rintro i j l hi hj nz rfl
    have e := h.closed i j hi hj
    change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) l = 0 at e
    rw [fusionClassBasis_mul_coeff, Int.natCast_eq_zero] at e
    exact nz e

/-- A category has near-integral fusion exactly when one complex character
of its based ring differs from the dimension at a single simple. -/
theorem isNearIntegralAt_iff_character (ρ : L) :
    IsNearIntegralAt k ρ ↔ ∃ χ : fusionMatrixAlgebra (C := C) k →+* ℂ,
      χ (fusionClassBasis k ρ) ≠ (fusionFPDim k ρ.rep : ℂ) ∧
      ∀ i : L, i ≠ ρ → χ (fusionClassBasis k i) = (fusionFPDim k i.rep : ℂ) := by
  rw [isNearIntegralAt_iff_basedRing, (B).isNearIntegralAt_iff (fusionBasedRingData_isFusion k).2]
  simp only [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
  rfl

/-- The missing-label formulation is equivalent to the rank condition. -/
theorem exists_nearIntegralAt_iff :
    (∃ ρ : L, IsNearIntegralAt k ρ) ↔
      ∃ S : ClosedSimpleClasses k C, (univ.filter S.mem).card + 1 = Fintype.card L := by
  constructor
  · rintro ⟨ρ,S,m⟩
    refine ⟨S, ?_⟩
    rw [show univ.filter S.mem = univ.erase ρ by ext i; simp [m],
      card_erase_add_one (mem_univ ρ), card_univ]
  rintro ⟨S,h⟩
  have card : (univ \ univ.filter S.mem).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  obtain ⟨ρ,e⟩ := card_eq_one.mp card
  refine ⟨ρ,S,fun i => ?_⟩
  have hi := Finset.ext_iff.mp e i
  simp only [mem_sdiff, mem_univ, mem_filter, true_and, mem_singleton] at hi
  exact not_iff_not.mp (by simpa using hi)

namespace IsNearIntegralAt
variable {k} {ρ : SimpleClass C} (h : IsNearIntegralAt k ρ)
include h

theorem basedRing : (B).IsNearIntegralAt ρ := (isNearIntegralAt_iff_basedRing k ρ).mp h

theorem fusion_natural {i : L} (hi : i ≠ ρ) :
    fusionFPDim k i.rep = fusionMultiplicity k i.rep ρ.rep ρ.rep := by
  rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
  have e := h.basedRing.integral_left (fusionBasedRingData_isFusion k).2 hi
  simpa only [PositiveBasis.coeff, show (B).basis = fusionClassBasis (C := C) k from rfl,
    fusionClassBasis_mul_coeff, Int.cast_natCast] using e.symm

theorem square_multiplicity {i : L} (hi : i ≠ ρ) :
    (fusionMultiplicity k ρ.rep ρ.rep i.rep : ℝ) = fusionFPDim k i.rep := by
  rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
  have e := h.basedRing.square_coeff (fusionBasedRingData_isFusion k).2 hi
  simpa only [PositiveBasis.coeff, show (B).basis = fusionClassBasis (C := C) k from rfl,
    fusionClassBasis_mul_coeff, Int.cast_natCast] using e

theorem no_other_constituent {i l : L} (hi : i ≠ ρ) (hl : l ≠ ρ) :
    fusionMultiplicity k i.rep ρ.rep l.rep = 0 := by
  have e := congrArg (fun x => (fusionClassBasis k).repr x l) (h.basedRing.mul_exceptional hi)
  rw [map_zsmul] at e
  simpa [show (B).basis = fusionClassBasis (C := C) k from rfl,
    fusionClassBasis_mul_coeff, Finsupp.single_eq_of_ne hl] using e

theorem generator : IsTensorGenerator ρ.rep := by
  apply (isTensorGenerator_iff_powerGenerates k ρ.rep).mpr
  rw [fusionObjectClass_rep]
  intro i
  by_cases hi : i = ρ
  · refine ⟨1, ?_⟩
    subst i
    change (fusionClassBasis k).repr (fusionClassBasis k ρ ^ 1) ρ ≠ 0
    simp
  · refine ⟨2, ?_⟩
    change (fusionClassBasis k).repr (fusionClassBasis k ρ ^ 2) i ≠ 0
    rw [sq, fusionClassBasis_mul_coeff]
    apply Int.natCast_ne_zero.mpr
    intro e
    exact (fusionFPDim_rep_pos k i).ne' (by rw [← h.square_multiplicity hi, e, Nat.cast_zero])

theorem quadratic :
    fusionFPDim k ρ.rep ^ 2 = (fusionMultiplicity k ρ.rep ρ.rep ρ.rep : ℝ) * fusionFPDim k ρ.rep +
      ∑ i ∈ univ.erase ρ, fusionFPDim k i.rep ^ 2 := by
  have e := h.basedRing.quadratic (fusionBasedRingData_isFusion k).2
  simp only [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
  simpa only [BasedRingData.nearKappa, BasedRingData.nearMass, PositiveBasis.coeff,
    show (B).basis = fusionClassBasis (C := C) k from rfl, fusionClassBasis_mul_coeff,
    Int.cast_natCast] using e

end IsNearIntegralAt
end CatLib
