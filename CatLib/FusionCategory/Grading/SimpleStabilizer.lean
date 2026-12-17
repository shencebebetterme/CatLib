/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:20:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GeneralizedTambaraYamagami
public import CatLib.FusionCategory.GradedComponents

/-! # Stabilizers of simples and the adjoint category

Under generalized Tambara–Yamagami rules all noninvertible simples have
the same stabilizer. Its labels are exactly those of the adjoint category.
See Natale, arXiv:1110.1686, Lemma 5.1 and Proposition 5.3.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The pointed fusion subcategory of invertible classes `g` fixing `X`
by left tensor multiplication, `g ⊗ X ≅ X`. -/
def ClosedSimpleClasses.leftStabilizer (X : C) : ClosedSimpleClasses k C := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  refine ClosedSimpleClasses.ofTensorClosed k
    (fun g => IsTensorInvertible g.rep ∧ Nonempty (g.rep ⊗ X ≅ X))
    ⟨isTensorInvertible_unit.of_iso (fusionUnitClassRepIso k).symm,
      ⟨whiskerRightIso (fusionUnitClassRepIso k) X ≪≫ λ_ X⟩⟩ ?_
  rintro a b g ⟨ha, ⟨ea⟩⟩ ⟨hb, ⟨eb⟩⟩ nz
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
  have inv := ha.tensor hb
  let := inv.simple
  let := isIso_of_hom_simple hf
  exact ⟨inv.of_iso (asIso f).symm, ⟨whiskerRightIso (asIso f) X ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso a.rep eb ≪≫ ea⟩⟩

variable [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) k
local notation "γ" => fusionUniversalGrading k C

/-- For invertible `g`, membership in `X ⊗ Xᘁ` is equivalent to fixing `X`. -/
theorem invertible_occurs_dual_iff {g : SimpleClass C} (hg : IsTensorInvertible g.rep)
    (i : SimpleClass C) :
    (B).Occurs i ((B).dual i) g ↔ Nonempty (g.rep ⊗ i.rep ≅ i.rep) := by
  rw [← (B).occurs_right_dual g i i, PositiveBasis.Occurs, fusion_coeff_ne_zero_iff]
  constructor
  · rintro ⟨f, hf⟩
    let := hg.isEquivalence_tensorLeft
    let : Simple (g.rep ⊗ i.rep) := simple_obj (tensorLeft g.rep) i.rep
    let := isIso_of_hom_simple hf
    exact ⟨(asIso f).symm⟩
  · rintro ⟨e⟩
    exact ⟨e.inv, fun hz => id_nonzero _ (e.inv_hom_id.symm.trans (by rw [hz, zero_comp]))⟩

/-- In any grading, a stabilizer of a simple has degree one. -/
theorem FusionGrading.degree_one_of_fixes {G : Type*} [Group G] (δ : FusionGrading k C G)
    {g i : SimpleClass C} (e : g.rep ⊗ i.rep ≅ i.rep) : δ.degree g = 1 := by
  have occ := (fusion_coeff_ne_zero_iff k g i i).mpr
    ⟨e.inv, fun hz => id_nonzero _ (e.inv_hom_id.symm.trans (by rw [hz, zero_comp]))⟩
  exact mul_right_cancel ((δ.mul_degree g i i occ).symm.trans (one_mul _).symm)

namespace HasGeneralizedTambaraYamagamiRules
variable (h : HasGeneralizedTambaraYamagamiRules C)
include h

/-- Every generator of the adjoint subcategory fixes every noninvertible
simple, using right transitivity to transport the stabilizing isomorphism. -/
theorem adjoint_generator_fixes {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep)
    {x g : SimpleClass C} (occ : (B).Occurs x ((B).dual x) g) :
    (ClosedSimpleClasses.leftStabilizer k i.rep).mem g := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  obtain ⟨f, hf⟩ := (fusion_coeff_dual_ne_zero_iff k x g).mp occ
  by_cases hx : IsTensorInvertible x.rep
  · let := (hx.pairing_isIso (x.repᘁ : C)).2
    let : Simple (x.rep ⊗ x.repᘁ) := (hx.tensor (hx.dual _)).simple
    let := isIso_of_hom_simple hf
    let e := asIso f ≪≫ (asIso (η_ x.rep (x.repᘁ : C))).symm
    exact ⟨isTensorInvertible_unit.of_iso e.symm, ⟨whiskerRightIso e i.rep ≪≫ λ_ _⟩⟩
  have sub := h.adjoint_le_pointed k
  rw [← ClosedSimpleClasses.invertibles_property k C] at sub
  have hg : IsTensorInvertible g.rep :=
    sub (x.rep ⊗ x.repᘁ) (fun Q _ _ inc => inc _ ⟨x.rep, trivial, inferInstance,
      ⟨Iso.refl _⟩⟩) g ⟨f, hf⟩
  obtain ⟨e⟩ := (invertible_occurs_dual_iff k hg x).mp occ
  obtain ⟨a, _, ⟨ea⟩⟩ := h.transitive_right k hx hi
  exact ⟨hg, ⟨whiskerLeftIso g.rep ea.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e a.rep ≪≫ ea⟩⟩

/-- The kernel of the universal degree is the stabilizer of any
noninvertible simple, so in particular the stabilizer is independent of `i`. -/
theorem degree_one_iff_stabilizer {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep)
    (g : SimpleClass C) :
    (γ).degree g = 1 ↔ (ClosedSimpleClasses.leftStabilizer k i.rep).mem g := by
  constructor
  · intro hg
    let S := ClosedSimpleClasses.leftStabilizer k i.rep
    have gen := ((B).universalDegree_eq_one_iff (fusionBasedRingData_isFusion k).2 g).mp hg
    apply (S.simple_rep g).mp
    refine S.isTensor.of_generated k ?_ gen
    rintro a ⟨x, _, ha⟩
    exact (S.simple_rep a).mpr (h.adjoint_generator_fixes k hi ha)
  · rintro ⟨_, ⟨e⟩⟩
    exact (γ).degree_one_of_fixes k e

/-- The stabilizer gives the entire adjoint fusion subcategory. -/
theorem adjoint_eq_stabilizer {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    adjointSubcategory (⊤ : ObjectProperty C) =
      (ClosedSimpleClasses.leftStabilizer k i.rep).property := by
  rw [← fusionUniversalGrading_neutral k C]
  funext X
  exact propext (forall_congr' fun g => imp_congr_right fun _ =>
    h.degree_one_iff_stabilizer k hi g)

/-- No other simple label occurs in the universal component of a
noninvertible simple. -/
theorem eq_of_degree_eq {i j : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep)
    (e : (γ).degree i = (γ).degree j) : i = j := by
  have hj : ¬ IsTensorInvertible j.rep := by
    intro hj
    obtain ⟨a, ha, occ⟩ := ((B).universalDegree_eq_iff_sameComponent
      (fusionBasedRingData_isFusion k).2 i j).mp e
    have one := ((B).universalDegree_eq_one_iff (fusionBasedRingData_isFusion k).2 a).mpr ha
    have inv : IsTensorInvertible a.rep := ((h.degree_one_iff_stabilizer k hi a).mp one).1
    obtain ⟨f, hf⟩ := (fusion_coeff_ne_zero_iff k a j i).mp occ
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    let := (inv.tensor hj).simple
    let := isIso_of_hom_simple hf
    exact hi ((inv.tensor hj).of_iso (asIso f).symm)
  obtain ⟨g, _, ⟨u⟩⟩ := h.transitive_left k hi hj
  have occ := (fusion_coeff_ne_zero_iff k g i j).mpr
    ⟨u.inv, fun hz => id_nonzero _ (u.inv_hom_id.symm.trans (by rw [hz, zero_comp]))⟩
  have one : (γ).degree g = 1 :=
    mul_right_cancel (((γ).mul_degree g i j occ).symm.trans (e.symm.trans (one_mul _).symm))
  obtain ⟨_, ⟨v⟩⟩ := (h.degree_one_iff_stabilizer k hi g).mp one
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨v.symm ≪≫ u⟩

end HasGeneralizedTambaraYamagamiRules
end CatLib
