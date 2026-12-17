/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:17:21 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.OrdinaryQuotient
public import CatLib.FusionCategory.Center.InductionGram
public import CatLib.FusionCategory.Center.CharacterConstituents

/-! # Disjointness of the induced positive and negative units -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter InducedUnit BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The chosen positive representative of the unit class is the unit upstairs. -/
def positiveLiftUnitIso : positive C (fusionUnitClass ℂ) ≅ 𝟙_ (Cover C) :=
  SphericalCover.isoMk (fusionUnitClassRepIso ℂ) ((comparison (C := C)).hom.naturality _)

/-- Negating a signed representative interchanges the two labels. -/
def oppositeSignedIso (b : Bool) (i : SimpleClass C) :
    opposite C (signedObject C b i) ≅ signedObject C (!b) i := by
  cases b with
  | false => exact Iso.refl _
  | true =>
    refine SphericalCover.isoMk (Iso.refl i.rep) ?_
    change 𝟙 _ ≫ (lift C i.rep).1.hom =
      (lift C i.rep).opposite.opposite.1.hom ≫ (doubleDual C).map (𝟙 _)
    simp [NormalizedLift.opposite_hom]

variable [Fintype (SimpleClass (Cover C))] [IsFusionCategory ℂ (Center (Cover C))]
    [Fintype (SimpleClass (Center (Cover C)))]

/-- No central simple restricts to a direct sum containing both the unit
and the negative lift of the unit. This holds in arbitrary rank and duality. -/
theorem unit_sign_restriction_disjoint (z : SimpleClass (Center (Cover C))) :
    let m (b : Bool) := restrictionCoeff ℂ (Center.forget (Cover C)) (simpleClasses C (b,fusionUnitClass ℂ)) z
    m true * m false = 0 := by
  let u := fusionUnitClass (C := C) ℂ
  let L := simpleClasses C
  let U : (L (false,u)).rep ≅ 𝟙_ (Cover C) := signedObjectIso C false u ≪≫ positiveLiftUnitIso C
  let E : (L (true,u)).rep ≅ opposite C (𝟙_ (Cover C)) := signedObjectIso C true u ≪≫ oppositeIso C (positiveLiftUnitIso C)
  have zero (l : SimpleClass (Cover C)) :
      Module.finrank ℂ ((L (true,u)).rep ⊗ l.rep ⟶ l.rep ⊗ (L (false,u)).rep) = 0 := by
    obtain ⟨⟨b,i⟩,rfl⟩ := L.surjective l
    let A := signedObject C b i
    let left := whiskerRightIso E _ ≪≫ whiskerLeftIso _ (signedObjectIso C b i) ≪≫
      oppositeTensorLeft C _ A ≪≫ oppositeIso C (λ_ A) ≪≫ oppositeSignedIso C b i ≪≫ (signedObjectIso C (!b) i).symm
    let right := whiskerLeftIso _ U ≪≫ ρ_ (L (b,i)).rep
    rw [(Linear.homCongr ℂ left right).finrank_eq,simpleClass_hom_finrank]
    cases b <;> simp [L]
  have gram := induction_gram_tensor (L (true,u)) (L (false,u))
  simp only [zero,Finset.sum_const_zero] at gram
  exact Finset.sum_eq_zero_iff.mp gram z (Finset.mem_univ z)

omit [IsFusionCategory ℂ (Center (Cover C))] [Fintype (SimpleClass (Center (Cover C)))] in
/-- The unit multiplicity in a central restriction is the multiplicity
of its simple in the induced unit. -/
theorem positiveUnit_restrictionCoeff (z : SimpleClass (Center (Cover C))) :
    restrictionCoeff ℂ (Center.forget (Cover C)) (simpleClasses C (false,fusionUnitClass ℂ)) z =
      Module.finrank ℂ (z.rep ⟶ centralInductionObj ℂ (𝟙_ (Cover C))) := by
  let I := inductionAdjunction (C := Cover C) ℂ
  rw [←adjoint_multiplicity ℂ I.2]
  exact (Linear.homCongr ℂ (Iso.refl _) (I.1.mapIso (signedObjectIso C false _ ≪≫ positiveLiftUnitIso C))).finrank_eq

/-- A central character constituent restricts with one copy of the ordinary
unit and zero copies of its negative lift. -/
theorem character_restriction_unit_sign {ι : Type*} (χ : ι → GrothendieckRing (Cover C) →+* ℂ) (inj : Function.Injective χ) :
    ∃ b : ι ↪ ↥(inducedUnitSupport (C := Cover C)), ∀ i,
      HasTransferCharacter (coverPivotal C) (b i).1.rep (χ i) ∧
      restrictionCoeff ℂ (Center.forget (Cover C)) (simpleClasses C (false,fusionUnitClass ℂ)) (b i).1 = 1 ∧
      restrictionCoeff ℂ (Center.forget (Cover C)) (simpleClasses C (true,fusionUnitClass ℂ)) (b i).1 = 0 := by
  obtain ⟨b,hb⟩ := character_constituent_lines (coverPivotal C) (coverPivotal_spherical C) χ inj
  refine ⟨b,fun i => ?_⟩
  have unit := (positiveUnit_restrictionCoeff C (b i).1).trans (hb i).2.2
  have h := unit_sign_restriction_disjoint C (b i).1
  dsimp only at h
  rw [unit,mul_one] at h
  exact ⟨(hb i).2.1,unit,h⟩

end CatLib.IntrinsicSphericalization
