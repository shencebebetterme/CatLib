/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:33:14 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Sphericalization.Rules

public import CatLib.Classification.RankFour.FixedCubic
public import CatLib.FusionCategory.Center.PerronTransfer
public import CatLib.Classification.RankFour.CubicInducedUnit

/-! # Signed integral coordinates of the ordinary Perron constituent -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization
open CharacterProjector InducedUnit
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

set_option maxHeartbeats 600000 in
/-- The central Perron constituent of the induced unit has relative dimension
E/D. Its restriction gives an integral signed expression with unit coefficient
one. No dimension-field or cutoff assumption enters. -/
theorem perron_signed_restriction_positive (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) :
    ∃ w : Fin 4 → ℤ,w 0=1 ∧
      (∑ i,(w i:ℂ)*positiveLiftDimension sd (e i)) =
        signedSquaredDimension sd/(fusionGlobalFPDim (C:=C) ℂ:ℂ) ∧
      ∀ a : Fin 4 → ℂ, (Parameters.read (signedTensor sd e)).IsCharacter a →
        ∃ r : ℝ, 0<r ∧ (∑ i,(w i:ℂ)*a i)=(r:ℂ) := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  let : Simple (𝟙_ (Cover sd)) := FusionCategory.simpleUnit ℂ
  let p := coverPivotal sd
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C:=Cover sd)
  let ψ := Complex.ofRealHom.comp χ
  let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
  have code : codegree ψ=2*D := by
    have eq := congrArg Complex.ofReal (ModularDimension.globalFPDim_of_character χ pos)
    rw [globalFPDim_twice sd] at eq
    simpa [codegree,ψ,D] using eq.symm
  obtain ⟨B,dim,transfer⟩ := exists_transfer_constituent p (coverPivotal_spherical sd)
    (fun i => cover_selfDual sd i.rep) ψ
  have db := dim
  rw [code,cover_dimension_eq_twice, mul_div_mul_left _ _ (two_ne_zero: (2:ℂ)≠0)] at dim
  have mult : Module.finrank ℂ (B.1.rep.1 ⟶ 𝟙_ (Cover sd))=1 := by
    have m := (InducedUnit.multiplicities p (SelfDualSphericalization.coverFusionMultiplicity_comm sd)).2 B.1
    simp only [B.2,ite_true] at m
    exact (adjointHomLinearEquiv ℂ (inductionAdjunction (C:=Cover sd) ℂ).2 B.1.rep
      (𝟙_ (Cover sd))).finrank_eq.symm.trans m
  let m (b : Bool) (i : Fin 4) := restrictionCoeff ℂ (Center.forget (Cover sd)) (simpleClasses sd (b,e i)) B.1
  let w (i) : ℤ := (m false i:ℤ)-m true i
  have u : m false 0=1 := by
    have iso := signedObjectIso sd false (e 0) ≪≫ eqToIso (congrArg (positive sd) hu) ≪≫ positiveUnitIso sd
    exact (Linear.homCongr ℂ iso (Iso.refl _)).finrank_eq.trans
      ((simple_hom_finrank_swap ℂ (𝟙_ (Cover sd)) B.1.rep.1).trans mult)
  have w0 : w 0=1 := by
    have hz := unit_sign_restriction_disjoint sd B.1
    rw [←hu] at hz
    change m true 0*m false 0=0 at hz
    rw [u,mul_one] at hz
    simp [w,u,hz]
  refine ⟨w,w0,?_,fun a char => ?_⟩
  · rw [←dim,fixed_restriction_dimension sd e]
    simp [w,m]
  obtain ⟨ξ,ev,_⟩ := cubic_cover_row sd e hu true _ (read_signedTensor sd e hu) _ char
  obtain ⟨r,hr,eq⟩ := perron_transfer_positive p (coverPivotal_spherical sd)
    (fun i => cover_selfDual sd i.rep) χ pos B.1 transfer db ξ
  refine ⟨r,hr,Eq.trans ?_ eq⟩
  rw [GrothendieckRing.of_eq_sum_simples ℂ B.1.rep.1,map_sum,←(simpleClasses sd).sum_comp,
    Fintype.sum_prod_type,Fintype.sum_bool,←Finset.sum_add_distrib,←e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zsmul_eq_mul,map_mul,map_intCast,ev]
  change ((w i:ℤ):ℂ)*a i=(m true i:ℂ)*(-1*a i)+(m false i:ℂ)*(1*a i)
  simp only [w,Int.cast_sub,Int.cast_natCast,neg_one_mul,one_mul,mul_neg,sub_mul]
  ring

end CatLib.RankFour
