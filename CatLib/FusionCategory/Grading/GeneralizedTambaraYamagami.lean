/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:18:21 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.FusionCategory.Grading.Nilpotence

/-! # Generalized Tambara–Yamagami fusion rules

The product of any two noninvertible simples is supported on the pointed
subcategory. The upper central series reaches sums of units in two steps.
The invertible objects act transitively from either side on the remaining
simple classes. See Natale, arXiv:1110.1686, §5.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib

/-- A nonpointed category has generalized Tambara–Yamagami rules if
`X ⊗ Y ∈ C_pt` whenever `X` and `Y` are noninvertible simples. -/
structure HasGeneralizedTambaraYamagamiRules (C : Type*) [Category* C] [Abelian C]
    [MonoidalCategory C] [RigidCategory C] : Prop where
  nonpointed : ¬ IsPointedTensorCategory (C := C)
  product : ∀ X Y : C, Simple X → Simple Y → ¬ IsTensorInvertible X →
    ¬ IsTensorInvertible Y → pointedSubcategory (X ⊗ Y)

namespace HasGeneralizedTambaraYamagamiRules
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (h : HasGeneralizedTambaraYamagamiRules C)

include k h in
/-- The adjoint subcategory is pointed, `C_ad ≤ C_pt`. -/
theorem adjoint_le_pointed :
    adjointSubcategory (⊤ : ObjectProperty C) ≤ pointedSubcategory := by
  intro X hx Q hQ hs inc
  apply hx Q hQ hs
  rintro Y ⟨Z, _, hz, ⟨e⟩⟩
  apply hQ.of_iso e.symm
  by_cases inv : IsTensorInvertible Z
  · exact inc _ (inv.tensor (inv.dual _))
  · have hn : ¬ IsTensorInvertible (Zᘁ : C) := by
      intro hd
      obtain ⟨_, _⟩ := hd.pairing_isIso_of_second Z
      exact inv (isTensorInvertible_of_pairing Z (Zᘁ : C))
    exact h.product Z _ hz (simple_rightDual k Z) inv hn Q hQ hs inc

include k h in
/-- Two adjoint steps suffice, `C⁽²⁾ = Vec`. -/
theorem upperCentral_two :
    tensorUpperCentral (C := C) 2 = IsSumOfTensorUnits := by
  let := SimpleClass.fintype k C
  have le := h.adjoint_le_pointed k
  rw [← ClosedSimpleClasses.invertibles_property k C] at le
  apply le_antisymm _ (units_le_upperCentral 2)
  rw [← tensorSerreClosure_unit k]
  intro X hx Q hQ hs _
  apply hx Q hQ hs
  rintro Y ⟨Z, hz, sz, ⟨e⟩⟩
  let S := ClosedSimpleClasses.invertibles k C
  have hi : IsTensorInvertible (SimpleClass.of Z).rep :=
    (S.simple_rep _).mp (S.isTensor.of_iso (SimpleClass.repOfIso Z).symm (le Z hz))
  obtain ⟨_, _⟩ := (hi.of_iso (SimpleClass.repOfIso Z)).pairing_isIso (Zᘁ : C)
  exact hQ.of_iso (asIso (η_ Z (Zᘁ : C)) ≪≫ e.symm) hQ.unit

include k h in
theorem nilpotent : IsNilpotentFusion C :=
  ⟨2, fun X => Iff.of_eq (congrFun (h.upperCentral_two k) X)⟩

variable [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) k

include h in
/-- An invertible simple occurs in the product of any two noninvertible simples. -/
theorem exists_invertible_constituent {i j : SimpleClass C}
    (hi : ¬ IsTensorInvertible i.rep) (hj : ¬ IsTensorInvertible j.rep) :
    ∃ g : SimpleClass C, IsTensorInvertible g.rep ∧ (B).Occurs i j g := by
  have hp := h.product _ _ inferInstance inferInstance hi hj
  rw [← ClosedSimpleClasses.invertibles_property k C] at hp
  obtain ⟨g, hg⟩ := (B).exists_product_index (fusionBasedRingData_isFusion k).2 i j
  exact ⟨g, hp g ((fusion_coeff_ne_zero_iff k i j g).mp hg), hg⟩

private theorem noninvertible_dual {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    ¬ IsTensorInvertible ((B).dual i).rep := by
  let := simple_rightDual k i.rep
  intro hd
  have inv := hd.of_iso (SimpleClass.repOfIso (i.repᘁ : C))
  obtain ⟨_, _⟩ := inv.pairing_isIso_of_second i.rep
  exact hi (isTensorInvertible_of_pairing i.rep (i.repᘁ : C))

include h in
/-- Natale 5.1(i). Given noninvertible simples `X,Y`, some invertible
`g` satisfies `g ⊗ X ≅ Y`. -/
theorem transitive_left {i j : SimpleClass C}
    (hi : ¬ IsTensorInvertible i.rep) (hj : ¬ IsTensorInvertible j.rep) :
    ∃ g : SimpleClass C, IsTensorInvertible g.rep ∧ Nonempty (g.rep ⊗ i.rep ≅ j.rep) := by
  obtain ⟨g, hg, occ⟩ := h.exists_invertible_constituent k hj (noninvertible_dual k hi)
  have hc := ((B).occurs_right_dual g i j).mpr occ
  obtain ⟨f, hf⟩ := (fusion_coeff_ne_zero_iff k g i j).mp hc
  let := hg.isEquivalence_tensorLeft
  let : Simple (g.rep ⊗ i.rep) := simple_obj (tensorLeft g.rep) i.rep
  let := isIso_of_hom_simple hf
  exact ⟨g, hg, ⟨(asIso f).symm⟩⟩

include h in
/-- Right transitivity `X ⊗ g ≅ Y` does not need a braiding. -/
theorem transitive_right {i j : SimpleClass C}
    (hi : ¬ IsTensorInvertible i.rep) (hj : ¬ IsTensorInvertible j.rep) :
    ∃ g : SimpleClass C, IsTensorInvertible g.rep ∧ Nonempty (i.rep ⊗ g.rep ≅ j.rep) := by
  obtain ⟨g, hg, occ⟩ := h.exists_invertible_constituent k (noninvertible_dual k hi) hj
  have hc := ((B).occurs_left_dual i g j).mpr occ
  obtain ⟨f, hf⟩ := (fusion_coeff_ne_zero_iff k i g j).mp hc
  let := hg.isEquivalence_tensorRight
  let : Simple (i.rep ⊗ g.rep) := simple_obj (tensorRight g.rep) i.rep
  let := isIso_of_hom_simple hf
  exact ⟨g, hg, ⟨(asIso f).symm⟩⟩

include h in
/-- There is a single noninvertible Frobenius–Perron dimension. -/
theorem fpDim_eq {i j : SimpleClass C}
    (hi : ¬ IsTensorInvertible i.rep) (hj : ¬ IsTensorInvertible j.rep) :
    fusionFPDim k i.rep = fusionFPDim k j.rep := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h.transitive_left k hi hj
  rw [← fusionFPDim_iso k e, fusionFPDim_tensor, fusionFPDim_rep_of_invertible k g hg, one_mul]

end HasGeneralizedTambaraYamagamiRules
end CatLib
