/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:21:52 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FieldRepresentatives
public import CatLib.FusionCategory.Witt.RuleClassification

/-! # Classification by fusion rules in characteristic zero

The same scalar comparison transports representatives in both directions.
Restricting to one fusion rule gives the corresponding generated subgroup.
On rules whose realizations are completely anisotropic, it also transports
a classification by explicit representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} {t : FusionTable n}

/-- Nondegeneracy forced by the complex fusion rule persists in every
algebraically closed characteristic-zero field. -/
theorem FusionTable.Relabels.nondegenerate_of_complex
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (h : Relabels (categoryRule k C) t)
    (nd : ∀ (D : Type 1) [Category.{0} D] [BraidedFusionCategory ℂ D]
      (e : Fin n ≃ SimpleClass D), categoryTable ℂ e = t → IsMugerNondegenerate D) :
    IsMugerNondegenerate C := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨D,c,b,⟨a⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  obtain ⟨e,u⟩ := h.exists_categoryTable
  exact a.nondegenerate_iff.mpr (nd D _ ((a.table e).symm.trans u))

namespace Witt

theorem Model.complexRepresentative_realizes (X : Model k) :
    RealizesRule t X.complexRepresentative ↔ RealizesRule t X :=
  ⟨X.complexRepresentative_rule.trans,X.complexRepresentative_rule.symm.trans⟩

variable (k)

theorem Model.overField_realizes (Y : Model ℂ) :
    RealizesRule t (Y.overField k) ↔ RealizesRule t Y :=
  ⟨(Y.overField_rule k).trans,(Y.overField_rule k).symm.trans⟩

theorem fieldComparison_rule (x : WittGroup k) (t : FusionTable n) :
    (∃ Y : Model ℂ, RealizesRule t Y ∧ classOf Y = fieldComparison k x) ↔
      ∃ X : Model k, RealizesRule t X ∧ classOf X = x := by
  constructor
  · rintro ⟨Y,h,e⟩
    exact ⟨_,(Y.overField_realizes k).mpr h,
      (fieldComparison k).injective ((Y.overField_class k).trans e)⟩
  rintro ⟨X,h,rfl⟩
  exact ⟨_,X.complexRepresentative_realizes.mpr h,X.complexRepresentative_class⟩

theorem fieldComparison_ruleSubgroup (t : FusionTable n) :
    (ruleSubgroup k t).map (fieldComparison k).toAddMonoidHom = ruleSubgroup ℂ t := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap,ruleSubgroup_le]
    intro X h
    change fieldComparison k (classOf X) ∈ ruleSubgroup ℂ t
    rw [← X.complexRepresentative_class]
    exact RealizesRule.mem (X.complexRepresentative_realizes.mpr h)
  apply ruleSubgroup_le.mpr
  intro Y h
  exact ⟨_,RealizesRule.mem ((Y.overField_realizes k).mpr h),Y.overField_class k⟩

/-- Extend an unlabelled braided classification to arbitrary ground fields.
The model indices refer to the fixed choice of scalar comparison. -/
theorem ClassifiesRule.overField {I : Type*} {m : I → Model ℂ}
    (a : ClassifiesRule t m) : ClassifiesRule t (fun i => (m i).overField k) where
  realizes i := ((m i).overField_realizes k).mpr (a.realizes i)
  anisotropic X h := X.complexRepresentative_anisotropic.mp
    (a.anisotropic _ (X.complexRepresentative_realizes.mpr h))
  distinct := by
    intro i j h
    apply a.distinct
    exact ((m i).overField_class k).symm.trans
      ((congrArg (fieldComparison k) h).trans ((m j).overField_class k))
  covers X h := by
    obtain ⟨i,e⟩ := a.covers _ (X.complexRepresentative_realizes.mpr h)
    exact ⟨i,(fieldComparison k).injective
      (X.complexRepresentative_class.symm.trans (e.trans ((m i).overField_class k).symm))⟩

end Witt
end CatLib
