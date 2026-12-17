/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:11:41 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Sphericalization.Rules

public import CatLib.Classification.RankFour.CubicUniformMoments
public import CatLib.Classification.RankFour.SphericalSecondMoment

/-! # Signs of all conjugate dimensions in the two unit sectors -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
  (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- On every constituent of the induced unit, every conjugate of the
normalized unsquared dimension is positive. -/
theorem cubicCentralDimension_pos (B : SimpleClass (Center (Cover sd))) (mem : B∈inducedUnitSupport)
    (τ : ℂ ≃ₐ[ℚ] ℂ) : 0<(τ (cubicCentralDimension sd B)).re := by
  let p := coverPivotal sd
  let h := coverPivotal_spherical sd
  let D := ∑ i : SimpleClass (Cover sd),pivotalDimension ℂ p i.rep^2
  obtain ⟨χ,distinct⟩ := InducedUnit.exists_full_character_family p (SelfDualSphericalization.coverFusionMultiplicity_comm sd)
  have dual (i j : SimpleClass (Cover sd)) :=
    congrArg (χ i) (GrothendieckRing.of_iso (cover_selfDual sd j.rep).some.symm)
  have nz (i) : codegree (χ i)≠0 := by
    have pos := (InducedUnit.codegree_positive (χ i) (dual i)).1
    intro e
    simp [e] at pos
  obtain ⟨b,dim⟩ := InducedUnit.constituents_of_characters p h (SelfDualSphericalization.coverFusionMultiplicity_comm sd)
    χ rfl dual distinct nz
  obtain ⟨i,hi⟩ := b.surjective ⟨B,mem⟩
  have hg := dim i
  rw [hi] at hg
  change pivotalDimension ℂ p B.rep.1=D/codegree (χ i) at hg
  have val : cubicCentralDimension sd B=(codegree (χ i))⁻¹ := by
    rw [cubicCentralDimension,←cover_dimension_eq_twice sd]
    change pivotalDimension ℂ p B.rep.1/D=_
    rw [hg]
    field_simp [sphericalGlobalDimension_ne_zero p h,nz i,D]
  rw [val,map_inv₀]
  obtain ⟨pos,real⟩ := InducedUnit.codegree_galois_positive (χ i) (dual i) τ.toRingEquiv
  change 0<(τ (codegree (χ i))).re at pos
  change (τ (codegree (χ i))).im=0 at real
  rw [←Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr real),←Complex.ofReal_inv,Complex.ofReal_re]
  exact inv_pos.mpr pos

omit [Fintype (SimpleClass C)] in
/-- Multiplicities of the unit and its sign translate are the indicator
functions of the induced-unit support and its translate. -/
theorem cubic_unit_multiplicities :
    let u := fusionUnitClass (C:=C) ℂ
    let m (s : Bool) (Z : SimpleClass (Center (Cover sd))) := restrictionCoeff ℂ (Center.forget (Cover sd))
      (simpleClasses sd (s,u)) Z
    let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    ∀ Z,m false Z=(if Z∈inducedUnitSupport then 1 else 0) ∧
      m true (q Z)=(if Z∈inducedUnitSupport then 1 else 0) := by
  dsimp only
  let I := (inductionAdjunction (C:=Cover sd) ℂ).1
  let u := fusionUnitClass (C:=C) ℂ
  let L := simpleClasses sd
  let m (s : Bool) (Z : SimpleClass (Center (Cover sd))) := restrictionCoeff ℂ (Center.forget (Cover sd)) (L (s,u)) Z
  let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
  have unit (Z : SimpleClass (Center (Cover sd))) : m false Z=
      if Z∈inducedUnitSupport then 1 else 0 := by
    rw [show m false Z=Module.finrank ℂ (Z.rep ⟶ I.obj (L (false,u)).rep) from
      (adjoint_multiplicity ℂ (inductionAdjunction (C:=Cover sd) ℂ).2 _ _).symm]
    have iso := signedObjectIso sd false u ≪≫ positiveUnitIso sd
    exact (Linear.homCongr ℂ (Iso.refl _) (I.mapIso iso)).finrank_eq.trans
      ((InducedUnit.multiplicities (coverPivotal sd) (SelfDualSphericalization.coverFusionMultiplicity_comm sd)).2 Z)
  have sign (Z : SimpleClass (Center (Cover sd))) : m true (q Z)=
      if Z∈inducedUnitSupport then 1 else 0 := by
    rw [show m true (q Z)=Module.finrank ℂ ((q Z).rep ⟶ I.obj (L (true,u)).rep) from
      (adjoint_multiplicity ℂ (inductionAdjunction (C:=Cover sd) ℂ).2 _ _).symm]
    exact (Linear.homCongr ℂ (Iso.refl _) (I.mapIso (RankThree.negativeUnitRepIso sd))).finrank_eq.trans
      ((centralSignPerm_multiplicity sd Z).trans
        ((InducedUnit.multiplicities (coverPivotal sd) (SelfDualSphericalization.coverFusionMultiplicity_comm sd)).2 Z))
  exact fun Z => ⟨unit Z,sign Z⟩

/-- The sign of the unit coefficient agrees with every conjugate of the
normalized central dimension, including the sign-translate sector. -/
theorem cubic_unit_sign_dimension (hu : e 0=fusionUnitClass ℂ) (B : SimpleClass (Center (Cover sd)))
    (τ : ℂ ≃ₐ[ℚ] ℂ) : 0≤(cubicRestriction sd e B 0:ℝ)*(τ (cubicCentralDimension sd B)).re := by
  let u := fusionUnitClass (C:=C) ℂ
  let L := simpleClasses sd
  let m (s : Bool) (Z : SimpleClass (Center (Cover sd))) := restrictionCoeff ℂ (Center.forget (Cover sd)) (L (s,u)) Z
  let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
  have unit (Z) := (cubic_unit_multiplicities sd Z).1
  have sign (Z) := (cubic_unit_multiplicities sd Z).2
  change ∀ Z,m false Z=(if Z∈inducedUnitSupport then 1 else 0) at unit
  change ∀ Z,m true (q Z)=(if Z∈inducedUnitSupport then 1 else 0) at sign
  have plus : 0≤(m false B:ℝ)*(τ (cubicCentralDimension sd B)).re := by
    rw [unit]
    split_ifs with pos
    · simpa using (cubicCentralDimension_pos sd B pos τ).le
    · simp
  have minus : (m true B:ℝ)*(τ (cubicCentralDimension sd B)).re≤0 := by
    obtain ⟨Z,rfl⟩ := q.surjective B
    rw [sign]
    split_ifs with pos
    · have opp : cubicCentralDimension sd (q Z)= -cubicCentralDimension sd Z := by
        unfold cubicCentralDimension
        rw [centralSignPerm_dimension,neg_div]
      simpa [opp] using (show -(τ (cubicCentralDimension sd Z)).re≤0 from
        neg_nonpos.mpr (cubicCentralDimension_pos sd Z pos τ).le)
    · simp
  rw [cubicRestriction,hu,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul]
  exact sub_nonneg.mpr (minus.trans plus)

end CatLib.RankFour
