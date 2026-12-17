/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:47:05 +08:00
-/
module

public import CatLib.FusionCategory.Center.NegativeInvolutionRows
public import CatLib.FusionCategory.Sphericalization.SignTranslateTwist

/-! # The ordinary and signed modular coordinates of a conjugate vacuum row

In the two rows for a conjugate of the vacuum and its central-sign translate,
the difference cancels the ordinary columns and doubles the signed columns.
Both columns of each signed pair have the same squared absolute coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (sd : SelfDualSimples C)
    [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))]

omit [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))] in
/-- The sign of a sphericalization as an invertible central object with negative pivot and twist. -/
def negativeCentralInvolution : NegativeCentralInvolution (coverPivotal sd) :=
  ⟨centralSign sd,centralSign_square sd,signObject_dimension sd,centralSign_twist sd⟩

omit [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))] in
theorem dualCodegree_eq_codegree (χ : GrothendieckRing (Cover sd) →+* ℂ) :
    dualCodegree χ = codegree χ := by
  have dual (i : SimpleClass (Cover sd)) :
      χ (GrothendieckRing.of (i.repᘁ : Cover sd)) = χ (GrothendieckRing.of i.rep) :=
    congrArg χ (GrothendieckRing.of_iso (cover_selfDual sd i.rep).some.symm)
  simp [dualCodegree,codegree,dual,pow_two]

omit [Fintype (SimpleClass (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))] in
/-- Evaluating the transfer row of a character on the sign translate of a
central column multiplies the entry by its value on the negative unit. -/
theorem sMatrix_sign_column {a : SimpleClass (Center (Cover sd))}
    {χ : GrothendieckRing (Cover sd) →+* ℂ}
    (transfer : HasTransferCharacter (coverPivotal sd) a.rep χ) (j : SimpleClass (Center (Cover sd))) :
    let r := ribbonCenterOfSpherical ℂ (coverPivotal sd) (coverPivotal_spherical sd)
    let J := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    r.sMatrix ℂ a (J j) = χ (GrothendieckRing.of (signObject sd)) * r.sMatrix ℂ a j := by
  exact NegativeCentralInvolution.sMatrix_sign_column (coverPivotal_spherical sd)
    (negativeCentralInvolution sd) transfer j

/-- The row of the sign translate of a conjugate vacuum is obtained by
conjugating the sign-translated vacuum entries in every column. The sign
on a column is the ratio of its two twists and belongs to `{1,-1}`. -/
theorem galois_translated_vacuum_row (σ : ℂ ≃+* ℂ)
    {B : ↥(inducedUnitSupport (C := Cover sd))}
    (transfer : HasTransferCharacter (coverPivotal sd) B.1.rep
      (σ.toRingHom.comp (pivotalCharacter (coverPivotal sd))))
    (dim : pivotalDimension ℂ (coverPivotal sd) B.1.rep.1 =
      (∑ i : SimpleClass (Cover sd), pivotalDimension ℂ (coverPivotal sd) i.rep^2) /
        codegree (σ.toRingHom.comp (pivotalCharacter (coverPivotal sd))))
    (W : SimpleClass (Center (Cover sd))) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    let D := ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ p i.rep^2
    let J := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    let s := twistScalar ℂ r (J W) / twistScalar ℂ r W
    (s = 1 ∨ s = -1) ∧ r.sMatrix ℂ (J B.1) W / D = σ (s * pivotalDimension ℂ p W.rep.1 / D) := by
  apply NegativeCentralInvolution.galois_translated_vacuum_row (coverPivotal_spherical sd)
    (negativeCentralInvolution sd) σ transfer _ W
  simpa only [dualCodegree_eq_codegree sd] using dim

omit [Fintype (SimpleClass (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]
    [IsFusionCategory ℂ (Center (Cover sd))] in
/-- The two labels are a central constituent and its translate by the central sign. -/
def signLabel {I : Type*} (X : I → SimpleClass (Center (Cover sd))) (b : Bool × I) :
    SimpleClass (Center (Cover sd)) :=
  (negativeCentralInvolution sd).signLabel X b

/-- The four entries indexed by a character, a conjugate of the vacuum,
and the central-sign translates of both. The normalization is the global
dimension of the spherical cover and the sign is the character on ε. -/
theorem exists_galois_sign_blocks {G I : Type*} (σ : G → ℂ ≃+* ℂ)
    (distinct : Function.Injective fun g => (σ g).toRingHom.comp (pivotalCharacter (coverPivotal sd)))
    (χ : I → GrothendieckRing (Cover sd) →+* ℂ) (inj : Function.Injective χ) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    let D := ∑ a : SimpleClass (Cover sd), pivotalDimension ℂ p a.rep^2
    let J := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    ∃ (B : G ↪ ↥(inducedUnitSupport (C := Cover sd))) (A : I ↪ ↥(inducedUnitSupport (C := Cover sd))),
      Function.Injective (signLabel sd fun g => (B g).1) ∧
      Function.Injective (signLabel sd fun i => (A i).1) ∧
      (∀ g W, (r.sMatrix ℂ (B g).1 W / D = σ g (pivotalDimension ℂ p W.rep.1 / D)) ∧
        (let s := twistScalar ℂ r (J W) / twistScalar ℂ r W
         (s=1 ∨ s= -1) ∧ r.sMatrix ℂ (J (B g).1) W / D = σ g (s * pivotalDimension ℂ p W.rep.1 / D))) ∧
      (∀ g, twistScalar ℂ r (B g).1 = 1 ∧ twistScalar ℂ r (J (B g).1) = -1) ∧
      (∀ i, twistScalar ℂ r (A i).1 = 1 ∧
        twistScalar ℂ r (J (A i).1) = χ i (GrothendieckRing.of (signObject sd))) ∧
      ∀ g i, let c := (σ g (codegree (χ i)))⁻¹
        let ε := χ i (GrothendieckRing.of (signObject sd))
        r.sMatrix ℂ (B g).1 (A i).1 / D = c ∧
        r.sMatrix ℂ (B g).1 (J (A i).1) / D = -c ∧
        r.sMatrix ℂ (J (B g).1) (A i).1 / D = ε * c ∧
        r.sMatrix ℂ (J (B g).1) (J (A i).1) / D = -(ε * c) := by
  intro p r D J
  obtain ⟨B,A,iB,iA,row,tB,tA,blocks⟩ := NegativeCentralInvolution.exists_galois_sign_blocks
    (coverPivotal_spherical sd) (negativeCentralInvolution sd) σ distinct χ inj
  refine ⟨B,A,iB,iA,row,tB,tA,fun g i => ?_⟩
  have z : (centralSign sd).1 = signObject sd := rfl
  simpa only [dualCodegree_eq_codegree sd,negativeCentralInvolution,z,p,r,D,J] using blocks g i

end CatLib.SelfDualSphericalization
