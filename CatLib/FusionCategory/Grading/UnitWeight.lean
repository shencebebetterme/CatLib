/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:14:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InducedNeutralIndex

/-!
# Detecting an equivalence of neutral components by lifts of the unit

The degree-one weight at the unit is either one or at least two. The
first case has a direct interpretation on the simple objects of the
source. No linearity or dominance is required for this dichotomy.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [Category* C] [FusionCategory k C]
    (γ : FusionGrading k D G) (F : D ⥤ C) [F.Additive] [F.Monoidal]
local notation "u" => fusionUnitClass (C := D) k

omit [F.Additive] in
/-- The tensor unit contributes exactly one to the degree-one weight. -/
theorem homWeight_unit_split :
    γ.homWeight F 1 (𝟙_ C) = 1 + ∑ i ∈ Finset.univ.erase (u),
      if γ.degree i = 1 then
        fusionFPDim k i.rep * (Module.finrank k (F.obj i.rep ⟶ 𝟙_ C) : ℝ) else 0 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let e : F.obj (u).rep ≅ 𝟙_ C :=
    F.mapIso (fusionUnitClassRepIso k) ≪≫ (Functor.Monoidal.εIso F).symm
  rw [γ.homWeight_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (u)),
    ite_eq_left γ.degree_unit, fusionFPDim_iso k (fusionUnitClassRepIso k), fusionFPDim_unit,
    (Linear.homCongr k e (Iso.refl (𝟙_ C))).finrank_eq,
    finrank_endomorphism_simple_eq_one k, Nat.cast_one, one_mul]

omit [F.Additive] in
/-- A second neutral simple lifting the unit contributes at least one more. -/
theorem two_le_homWeight_unit {i : SimpleClass D} (hi : γ.degree i = 1)
    (hne : i ≠ (u)) (r : ∃ f : F.obj i.rep ⟶ 𝟙_ C, f ≠ 0) :
    2 ≤ γ.homWeight F 1 (𝟙_ C) := by
  have p : 1 ≤ (Module.finrank k (F.obj i.rep ⟶ 𝟙_ C) : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr r)
  have di : 1 ≤ fusionFPDim k i.rep := by
    let := AdmitsFusion.ofExisting k D
    exact TensorCategory.FrobeniusPerron.one_le_FPdim k i.rep (Simple.not_isZero _)
  rw [γ.homWeight_unit_split,← one_add_one_eq_two]
  apply add_le_add_right
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j : SimpleClass D => if γ.degree j = 1 then
      fusionFPDim k j.rep * (Module.finrank k (F.obj j.rep ⟶ 𝟙_ C) : ℝ) else 0)
    (fun j _ => ?_) (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ i⟩))
  · rw [ite_eq_left hi]
    exact one_le_mul_of_one_le_of_one_le di p
  · split
    · exact mul_nonneg (fusionFPDim_rep_pos k j).le (Nat.cast_nonneg _)
    · exact le_rfl

omit [F.Additive] in
/-- Weight one amounts to the uniqueness of the neutral simple lying
over the tensor unit. -/
theorem homWeight_unit_eq_one_iff :
    γ.homWeight F 1 (𝟙_ C) = 1 ↔
      ∀ i : SimpleClass D, γ.degree i = 1 → (∃ f : F.obj i.rep ⟶ 𝟙_ C, f ≠ 0) → i = (u) := by
  constructor
  · intro e i hi r
    by_contra ne
    have h := γ.two_le_homWeight_unit F hi ne r
    rw [e] at h
    exact (by norm_num : ¬ (2 : ℝ) ≤ 1) h
  · intro h
    rw [γ.homWeight_unit_split,add_eq_left]
    apply Finset.sum_eq_zero
    intro i hmem
    split
    next hi =>
      have z : Module.finrank k (F.obj i.rep ⟶ 𝟙_ C) = 0 :=
        Nat.eq_zero_of_not_pos fun p => (Finset.mem_erase.mp hmem).1
          (h i hi (Module.finrank_pos_iff_exists_ne_zero.mp p))
      rw [z,Nat.cast_zero,mul_zero]
    next => rfl

omit [F.Additive] in
theorem homWeight_unit_gap :
    γ.homWeight F 1 (𝟙_ C) = 1 ∨ 2 ≤ γ.homWeight F 1 (𝟙_ C) := by
  rw [γ.homWeight_unit_eq_one_iff F]
  by_cases h : ∀ i : SimpleClass D, γ.degree i = 1 →
      (∃ f : F.obj i.rep ⟶ 𝟙_ C, f ≠ 0) → i = (u)
  · exact Or.inl h
  push Not at h
  obtain ⟨i,hi,r,ne⟩ := h
  exact Or.inr (γ.two_le_homWeight_unit F hi ne r)

variable [Fintype (SimpleClass C)]
    [(γ.degreeKernel (TensorConstituents.ofFunctor k F).toTensorRelation).Normal]
    (dom : IsDominant F)

theorem inducedNeutral_isEquivalence_iff_unit [F.Linear k] :
    (γ.inducedNeutral F dom).IsEquivalence ↔
      ∀ i : SimpleClass D, γ.degree i = 1 → (∃ f : F.obj i.rep ⟶ 𝟙_ C, f ≠ 0) → i = (u) :=
  (γ.inducedNeutral_isEquivalence_iff F dom).trans (γ.homWeight_unit_eq_one_iff F)

end CatLib.FusionGrading
