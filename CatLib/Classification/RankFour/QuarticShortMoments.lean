/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:29:08 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.NumberTheory.ShortFejerBounds

public import CatLib.Classification.RankFour.QuarticPositiveMeasure

/-! # The order-eight Fejér estimate for the unsquared quartic twist measure -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

export CatLib.TwistMoments (unsquared_fejer_seven)

open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The short unsquared moment bound of §3 for an actual nonspherical cover
whose quartic signed dimension field does not contain the square root of five. -/
theorem quartic_short_moment_budget (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (degree : Module.finrank ℚ (IntermediateField.adjoin ℚ {(fusionGlobalFPDim (C := C) ℂ : ℂ)})=4)
    (ns : ¬AdmitsSphericalStructure C) (outside : (Real.sqrt 5 : ℂ) ∉ signedDimensionField sd) :
    2*(reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re +
      (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re ≤ 9/8 := by
  classical
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  obtain ⟨m,w,z,pos,unit,mass,plus,_,mom⟩ := quartic_positive_twist_measure sd e degree ns
  have rank : Fintype.card (SimpleClass C)=4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  have four : Module.finrank ℚ K=4 := by
    rw [show K = _ from signedDimensionField_eq_perron sd (degree.trans rank.symm),degree]
  have real : ∀ x ∈ K, star x=x := by
    have ext : (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp K.val=K.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      rintro _ ⟨i,rfl⟩
      change star (positiveLiftDimension sd i) = positiveLiftDimension sd i
      have eq : pivotalDimension ℂ (coverPivotal sd) (positive sd i) = positiveLiftDimension sd i := coverPivotal_dimension sd _
      rw [←eq]
      exact sphericalDimension_real _ (coverPivotal_spherical sd) _
    exact fun x hx => DFunLike.congr_fun ext ⟨x,hx⟩
  apply plus.trans (unsquared_fejer_seven w z pos ?_ mass ?_)
  · intro i
    obtain ⟨k,hk,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (unit i)
    exact Complex.norm_eq_one_of_pow_eq_one h hk.ne'
  · exact fun n lo hi => mom n lo (quartic_short_intersections K four real outside n lo hi)

end CatLib.RankFour
