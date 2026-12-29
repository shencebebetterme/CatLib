/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:35:07 +08:00
-/
module

public import CatLib.Modular.DatumReindex
public import CatLib.Modular.PointedCriterion
public import CatLib.Models.GradedVec.Twist.SignedMetric
import CatLib.Modular.CategoricalDimensionQuotient
import CatLib.Modular.CharacterTranslation
import CatLib.TensorCategory.GroupRingCategorification

/-! # Pointed categorifications of modular data

A complex modular datum admits a pointed categorification if and only
if every vacuum entry has square one. The entries may have either sign.
The proof recovers an abelian group on the original labels, realizes its
quadratic form by an abelian 3-cocycle and modifies the ribbon structure
by the recovered dimension character.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory MonoidalCategory FusionCenter
open AbelianThreeCocycle AbelianThreeCocycle.RibbonModel
set_option backward.isDefEq.respectTransparency false

section Categories
variable {I : Type*} [Fintype I] [DecidableEq I]
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {D : ModularDatum ℂ I} (Q : D.Categorification C)

include Q in
/-- In every categorification the same numerical test detects pointedness. -/
theorem Categorification.pointed_iff_dim_sq :
    IsPointedTensorCategory (C := C) ↔ ∀ i, D.S D.vacuum i ^ 2 = 1 := by
  let := Fintype.ofEquiv I Q.indices
  constructor
  · intro pt i
    rw [← Q.sMatrix_eq, ModularDimension.vacuum_label Q, sMatrix_vacuum_over]
    exact ribbonDimension_sq_of_invertible Q.ribbon (pt _ inferInstance)
  · intro hd X hX
    have hp := D.pointed_iff_dim_sq.mpr hd
    obtain ⟨i, hi⟩ := Q.indices.surjective (SimpleClass.of X)
    have e : (Q.indices i).rep ≅ X :=
      eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso X
    refine IsTensorInvertible.of_iso ?_ e
    let Y := (Q.indices (D.based.dual i)).rep
    have f : Nonempty (Y ⊗ (Q.indices i).rep ≅ 𝟙_ C) := by
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
      apply GrothendieckRing.iso_of_eq_simple ℂ
      unfold Y
      rw [GrothendieckRing.of_tensor, ← Q.on_basis, ← Q.on_basis, ← map_mul, hp i,
        map_one, GrothendieckRing.of_unit]
    exact ⟨Y, ⟨(β_ _ _) ≪≫ f.some⟩, f⟩

end Categories

section Graded
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (D : ModularDatum ℂ G)
    (hm : ∀ g h, D.based.basis (g*h) = D.based.basis g * D.based.basis h)

include hm in
/-- With group-like labels the actual model can be chosen on the
same grading group. Its diagonal braiding is the corrected twist. -/
theorem exists_graded_categorification :
    ∃ (v : cocycles G ℂˣ) (Q : D.Categorification (RibbonModel v)),
      Q.indices = labels v ∧
      Q.ribbon = signedRibbon v (D.dimensionSign hm) (D.dimensionSign_sq hm) ∧
      ∀ g, v.val.2 g g = D.pointedQuadratic hm g := by
  let χ := D.dimensionSign hm
  let hχ : ∀ g, χ g ^ 2 = 1 := D.dimensionSign_sq hm
  obtain ⟨v,hv,_,hu,hs,ht⟩ :=
    (D.pointedForm hm).exists_signed_model (D.pointedForm_isMetric hm) χ hχ
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  let r := signedRibbon v χ hχ
  have u : labels v D.vacuum = fusionUnitClass ℂ := D.vacuum_eq_one hm ▸ hu
  have s (i j : G) : r.sMatrix ℂ (labels v i) (labels v j) = D.S i j :=
    (hs i j).trans (D.pointedForm_sMatrix hm i j).symm
  have t (i : G) : twistScalar ℂ r (labels v i) = (↑(D.T i)⁻¹ : ℂ) := by
    refine (ht i).trans ?_
    change (χ i : ℂ) * ((χ i * (D.T i)⁻¹ : ℂˣ) : ℂ) = _
    rw [← Units.val_mul, ← mul_assoc, ← pow_two, hχ, one_mul]
  exact ⟨v, D.categorificationOfMatrices r (labels v) u s t, rfl, rfl, hv⟩

end Graded

variable {I : Type*} [Fintype I] [DecidableEq I] (D : ModularDatum ℂ I)

/-- Existence of a pointed complex modular tensor category realizing
both matrices, with no prescribed group law and no positivity assumption. -/
theorem pointed_realization_iff :
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : BraidedFusionCategory ℂ C),
      IsPointedTensorCategory (C := C) ∧ Nonempty (D.Categorification C)) ↔
      ∀ i, D.S D.vacuum i ^ 2 = 1 := by
  constructor
  · rintro ⟨C, _, _, pt, ⟨Q⟩⟩
    exact Q.pointed_iff_dim_sq.mp pt
  · intro hd
    let e := (Fintype.equivFin I).symm
    have hp := (D.reindex e).pointed_iff_dim_sq.mpr (by intro i; simp [hd])
    let := hp.labelCommGroup (D.reindex e).vacuum_basis
    obtain ⟨v, Q, _⟩ := (D.reindex e).exists_graded_categorification hp.basis_product
    let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
    let Q' := Q.unreindex e
    exact ⟨RibbonModel v, inferInstance, inferInstance, Q'.pointed_iff_dim_sq.mpr hd, ⟨Q'⟩⟩

/-- Every abstract pointed complex modular datum is realizable. -/
theorem realizable_of_pointed (hp : D.based.IsPointed) : D.IsRealizable := by
  obtain ⟨C,hc,hf,_,Q⟩ := D.pointed_realization_iff.mpr (D.pointed_iff_dim_sq.mp hp)
  exact ⟨C,hc,hf,Q⟩

end CatLib.ModularDatum
