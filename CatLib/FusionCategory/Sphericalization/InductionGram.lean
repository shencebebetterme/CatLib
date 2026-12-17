/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:32:15 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionGram
public import CatLib.FusionCategory.Sphericalization.SignedCharacters

/-! # The unit and invertible columns of central restriction in a signed cover -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (sd : SelfDualSimples C)

/-- Either lift of an invertible simple is invertible. The cover's evaluation and
coevaluation forget to the corresponding isomorphisms downstairs. -/
theorem signed_invertible (b : Bool) {i : SimpleClass C} (inv : IsTensorInvertible i.rep) :
    IsTensorInvertible ((simpleClasses sd (b,i)).rep) := by
  let A := (simpleClasses sd (b,i)).rep
  let F := SphericalCover.forget (SphericalCover.fourthSquare (comparison sd))
  let e : A.obj ≅ i.rep := F.mapIso (SphericalCover.signedRepIso (comparison sd) b i)
  obtain ⟨Y,⟨l⟩,⟨r⟩⟩ := inv
  have h : IsTensorInvertible A.obj := ⟨Y,⟨whiskerRightIso e Y ≪≫ l⟩,⟨whiskerLeftIso Y e ≪≫ r⟩⟩
  obtain ⟨ev,coev⟩ := h.pairing_isIso (A.objᘁ : C)
  let : IsIso (F.map (ε_ A (Aᘁ : Cover sd))) := ev
  let : IsIso (F.map (η_ A (Aᘁ : Cover sd))) := coev
  exact (isTensorInvertible_iff_pairing_isIso A (Aᘁ : Cover sd)).mpr
    ⟨isIso_of_reflects_iso _ F,isIso_of_reflects_iso _ F⟩

variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- The restrictions of a central simple cannot contain both signed units.
The corresponding Gram entry vanishes because the sign fixes no simple class. -/
theorem unit_sign_restriction_disjoint (z : SimpleClass (Center (Cover sd))) :
    let m (b : Bool) := restrictionCoeff ℂ (Center.forget (Cover sd))
      (simpleClasses sd (b,fusionUnitClass ℂ)) z
    m true * m false = 0 := by
  let u := fusionUnitClass (C := C) ℂ
  let L := simpleClasses sd
  let F := SphericalCover.forget (SphericalCover.fourthSquare (comparison sd))
  let U : (L (false,u)).rep ≅ 𝟙_ (Cover sd) := signedObjectIso sd false u ≪≫ positiveUnitIso sd
  let E : (L (true,u)).rep ≅ signObject sd :=
    signedObjectIso sd true u ≪≫ SphericalCover.isoMk (F.mapIso (positiveUnitIso sd)) (by
      change (positiveUnitIso sd).hom.1 ≫ ((-1:ℂ) • _) = ((-1:ℂ) • _) ≫ _
      rw [Linear.comp_smul,Linear.smul_comp,(positiveUnitIso sd).hom.2]
      rfl)
  have zero (l : SimpleClass (Cover sd)) :
      Module.finrank ℂ ((L (true,u)).rep ⊗ l.rep ⟶ l.rep ⊗ (L (false,u)).rep) = 0 := by
    obtain ⟨⟨b,i⟩,rfl⟩ := L.surjective l
    let left := whiskerRightIso E _ ≪≫ whiskerLeftIso _ (signedObjectIso sd b i) ≪≫
      signTensor sd b i ≪≫ (signedObjectIso sd (!b) i).symm
    let right := whiskerLeftIso _ U ≪≫ ρ_ (L (b,i)).rep
    rw [(Linear.homCongr ℂ left right).finrank_eq,simpleClass_hom_finrank]
    cases b <;> simp [L]
  have gram := induction_gram_tensor (L (true,u)) (L (false,u))
  simp only [zero,Finset.sum_const_zero] at gram
  exact (Finset.sum_eq_zero_iff.mp gram z (Finset.mem_univ z))

end CatLib.SelfDualSphericalization
