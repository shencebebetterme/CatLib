/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:48:45 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Nonreal
public import CatLib.Modular.PositiveTwist

/-! # Characters, FP dimensions and Verlinde eigenvalues at every type and level -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {k : ℕ}
local notation "R" => RibbonCategory.ribbon (C := W t k)
local notation "l" => Model.labels (quantumModel t k)

theorem quantumModel_positive (t : DynkinType) (k : ℕ) :
    PositiveRibbon (RibbonCategory.ribbon (C := W t k)) := by
  apply (positiveRibbon_iff _).mpr
  intro i
  obtain ⟨a,rfl⟩ := (quantumModel t k).labels.surjective i
  exact ⟨_,a.qdim_pos,quantumModel_qdim t k a⟩

theorem quantumModel_fpDim (a : Weight t k) :
    fusionFPDim ℂ (l a).rep = a.qdim := by
  apply Complex.ofReal_injective
  rw [← quantumModel_positive t k]
  exact quantumModel_qdim t k a

theorem quantumModel_character (a b : Weight t k) :
    (R).sMatrix ℂ (l a) (l b) = t.character k a.val b * (b.qdim : ℂ) := by
  let o := Weight.vacuum t k
  apply mul_left_cancel₀ (t.normalizedS_vacuum_ne_zero k o)
  have h : t.normalizedS k o o * (R).sMatrix ℂ (l a) (l b) = t.normalizedS k a b :=
    congrFun (congrFun (quantumModel_normalizedS t k) a) b
  rw [h, mul_left_comm, mul_comm _ (b.qdim : ℂ), ← t.normalizedS_vacuum_qdim, character_alcove,
    div_mul_cancel₀ _ (t.normalizedS_vacuum_ne_zero k b)]

theorem eigenvalueField_le_iff (K : IntermediateField ℚ ℂ) :
    eigenvalueField t k ≤ K ↔ ∀ a b : Weight t k, t.character k a.val b ∈ K := by
  rw [eigenvalueField,verlindeField_le_iff]
  constructor
  · intro h a b
    have e : (b.qdim : ℂ) ∈ K := by
      have v := h (l b) (l (Weight.vacuum t k))
      simpa only [quantumModel_character,character_qdim,Weight.qdim_vacuum,
        Complex.ofReal_one,mul_one] using v
    have x := K.div_mem (h (l a) (l b)) e
    rwa [quantumModel_character,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr b.qdim_pos.ne')] at x
  · intro h i j
    obtain ⟨a,rfl⟩ := (l).surjective i
    obtain ⟨b,rfl⟩ := (l).surjective j
    rw [quantumModel_character]
    exact K.mul_mem (h a b) (by simpa only [character_qdim] using h b (Weight.vacuum t k))

theorem probe_mem (a b : Weight t k) :
    t.probeValue k a.integrableModule b.val ∈ eigenvalueField t k := by
  rw [probeValue_integrable,a.actualCharacter_eq b (t.characters a)]
  exact (eigenvalueField_le_iff _).mp le_rfl a b

end CatLib.WZW
