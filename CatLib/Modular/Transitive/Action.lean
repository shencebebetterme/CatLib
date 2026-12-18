/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:38:44 +08:00
-/
module

public import CatLib.FusionCategory.Transitive.Perron
public import CatLib.Modular.LinearGalois
public import CatLib.Modular.HigherGaussGalois

/-! # Transitive Galois action and independent Perron dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "f" => fusionFPDim ℂ
variable (r : RibbonStructure C)
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

/-- Transitivity of a modular category in the sense of Ng, Wang and Zhang.
Row labels are characterized by their normalized Hopf links. -/
structure Action : Prop where
  modular : r.IsModular ℂ
  move : ∀ i : L, ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ j : L, σ (d j) = S i j / d i

theorem hopf (i j : L) :
    hopfLinkCharacter r i (simpleBasis ℂ j) = S i j / d i := by
  rw [simpleBasis_apply,hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension]

theorem vacuum (j : L) : hopfLinkCharacter r u (simpleBasis ℂ j) = d j := by
  rw [hopf,ribbonDimension_vacuum,div_one,sMatrix_vacuum_over]

variable {r}

theorem Independent.action (h : Independent C) (hm : r.IsModular ℂ) : Action r := by
  obtain ⟨τ,hτ⟩ := h.all_characters (hopfLinkCharacter r (fusionUnitClass ℂ))
  refine ⟨hm,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := h.all_characters (hopfLinkCharacter r i)
  refine ⟨τ.symm.trans σ,fun j => ?_⟩
  have e : τ (f j.rep:ℂ) = d j := by rw [hτ,← simpleBasis_apply,vacuum]
  rw [← e,AlgEquiv.trans_apply,τ.symm_apply_apply,hσ,← simpleBasis_apply,hopf]

namespace Action
variable (h : Action r)
include h

theorem independent_dimension : LinearIndependent ℤ fun i : L => d i := by
  have lin := CharacterOrbit.independent (simpleBasis ℂ) (hopfLinkCharacter r (fusionUnitClass ℂ))
    (hopfLinkCharacter r) (hopfLinkCharacter_injective_of_isModular r h.modular) (by
      intro i
      obtain ⟨σ,move⟩ := h.move i
      exact ⟨σ,fun j => by rw [vacuum,hopf,move]⟩)
  simpa only [vacuum] using lin

theorem perron : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ j : L, σ (d j) = (f j.rep:ℂ) := by
  obtain ⟨i,hi⟩ := characters_exhaustive (simpleBasis (C := C) ℂ) (hopfLinkCharacter r)
    (hopfLinkCharacter_injective_of_isModular r h.modular) rfl
    (Complex.ofRealHom.comp (fusionFPCharacter ℂ))
  obtain ⟨σ,move⟩ := h.move i
  exact ⟨σ,fun j => by rw [move,← hopf,hi,simpleBasis_apply];simp⟩

theorem independent : Independent C := by
  obtain ⟨σ,move⟩ := h.perron
  unfold Independent
  simp_rw [← move]
  exact h.independent_dimension.map' σ.toRingHom.toIntLinearMap
    (LinearMap.ker_eq_bot.mpr σ.injective)

theorem self_dual (i : L) : fusionDualClass ℂ i = i := h.independent.dual i

theorem invertible (i : L) (hi : IsTensorInvertible i.rep) : i = u :=
  h.independent.invertible i hi

theorem dimension_injective : Function.Injective (ribbonSimpleDimension r) :=
  h.independent_dimension.injective

theorem squares {i j : L} (eq : d i^2 = d j^2) : i = j := by
  obtain ⟨σ,per⟩ := h.perron
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with e|e
  · exact h.dimension_injective e
  · have neg := congrArg σ e
    rw [map_neg,per,per,← Complex.ofReal_neg,Complex.ofReal_inj] at neg
    linarith [fusionFPDim_rep_pos ℂ i,fusionFPDim_rep_pos ℂ j]

end Action

end CatLib.Transitive
