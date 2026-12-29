/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:34:12 +08:00
-/
module

public import CatLib.FusionRing.RankFive.Commutativity
public import CatLib.FusionCategory.Grothendieck.TraceBasis
public import CatLib.FusionCategory.Sphericalization.SignedSymmetries
public import CatLib.FusionCategory.Sphericalization.SignedDimensionCharacter
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Commutativity in rank five

The ordinary Grothendieck ring, the signed quotient and finally the
Grothendieck ring of the spherical cover are all commutative.
In particular we use no assumption on braidings or on the existence of
a spherical structure on the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

namespace IntrinsicSphericalization

variable (C)

theorem signedGrothendieckBasis_mul_coeff (i j l : SimpleClass C) :
    (signedGrothendieckBasis C).repr
      (signedGrothendieckBasis C i * signedGrothendieckBasis C j) l =
      signedCoefficient C i j l := by
  rw [signedGrothendieckBasis_mul]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Module.Basis.repr_self_apply,smul_eq_mul]
  simp [mul_ite]

theorem signed_table_symmetries :
    Symmetries (fusionUnitClass ℂ) (fusionDualClass ℂ) (signedCoefficient C) :=
  signed_symmetries C (Equiv.refl _) rfl (fun _ => rfl)

def signedTraceBasis : IntegralTraceBasis (SimpleClass C) (signedGrothendieckRing C) where
  basis := signedGrothendieckBasis C
  unit := fusionUnitClass ℂ
  dual := fusionDualClass ℂ
  invol := fusionDualClass_involutive ℂ
  one := by rw [signedGrothendieckBasis_apply,GrothendieckRing.of_iso positiveUnitIso,
    GrothendieckRing.of_unit,map_one]
  pair i j := by
    rw [signedGrothendieckBasis_mul_coeff,(signed_table_symmetries C).pairing]
    simp [(fusionDualClass_involutive ℂ).injective.eq_iff]

end IntrinsicSphericalization

namespace RankFive

variable (rank : Fintype.card (SimpleClass C) = 5)
include rank

theorem grothendieck_comm (x y : GrothendieckRing C) : Commute x y := by
  refine isMulCommutative_iff.mp ((simpleTraceBasis ℂ C).commutative
    (Complex.ofRealHom.comp (fusionFPCharacter ℂ)) ?_ ?_ ?_ rank) x y
  · intro i
    simp [simpleTraceBasis,simpleBasis_apply,fusionFPCharacter_of,fusionFPDim_rep_pos]
  · intro i
    simp [simpleTraceBasis,simpleBasis_apply,fusionFPCharacter_of,
      fusionFPDim_iso ℂ (fusionDualClassRepIso ℂ i),fusionFPDim_dual_rep]
  · intro i j
    simp only [simpleTraceBasis,simpleBasis_mul_coeff]
    simpa only [fusionDualClass_involutive ℂ _] using congrArg ((↑) : ℕ → ℤ)
      (fusionMultiplicity_dual ℂ i (fusionDualClass ℂ i) j)

theorem multiplicity_comm (i j l : SimpleClass C) :
    fusionMultiplicity ℂ i.rep j.rep l.rep = fusionMultiplicity ℂ j.rep i.rep l.rep := by
  apply Int.ofNat_inj.mp
  rw [← simpleBasis_mul_coeff,← simpleBasis_mul_coeff,(grothendieck_comm rank _ _).eq]

theorem signed_comm (x y : signedGrothendieckRing C) : Commute x y := by
  let := SimpleClass.fintype ℂ (Cover C)
  refine isMulCommutative_iff.mp ((signedTraceBasis C).commutative
    (signedDimensionCharacter C) ?_ ?_ ?_ rank) x y
  · intro i
    obtain ⟨t,pt,h⟩ := positive_rep (C := C) i
    change simpleDimension C i = (t : ℂ) at h
    simpa only [signedTraceBasis,signedDimensionCharacter_apply,h,Complex.ofReal_re] using pt
  · intro i
    simp only [signedTraceBasis,signedDimensionCharacter_apply,simpleDimension_dual]
  · intro i j
    simp only [signedTraceBasis,signedGrothendieckBasis_mul_coeff]
    simpa only [fusionDualClass_involutive ℂ _] using
      ((signed_table_symmetries C).anti i (fusionDualClass ℂ i) j).symm

theorem signedCoefficient_comm (i j l : SimpleClass C) :
    signedCoefficient C i j l = signedCoefficient C j i l := by
  rw [← signedGrothendieckBasis_mul_coeff,← signedGrothendieckBasis_mul_coeff,
    (signed_comm rank _ _).eq]

theorem signMultiplicity_comm (a : Bool) (i j l : SimpleClass C) :
    signMultiplicity C a i j l = signMultiplicity C a j i l := by
  have d := signedCoefficient_comm rank i j l
  have t := signMultiplicity_add C i j l
  rw [multiplicity_comm rank,← signMultiplicity_add] at t
  unfold signedCoefficient at d
  cases a <;> omega

theorem cover_multiplicity_comm (i j l : SimpleClass (Cover C)) :
    fusionMultiplicity ℂ i.rep j.rep l.rep = fusionMultiplicity ℂ j.rep i.rep l.rep := by
  obtain ⟨⟨a,i⟩,rfl⟩ := (simpleClasses C).surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := (simpleClasses C).surjective j
  obtain ⟨⟨c,l⟩,rfl⟩ := (simpleClasses C).surjective l
  rw [fusionMultiplicity_congr ℂ (signedObjectIso C a i) (signedObjectIso C b j)
        (signedObjectIso C c l),
    fusionMultiplicity_congr ℂ (signedObjectIso C b j) (signedObjectIso C a i)
        (signedObjectIso C c l),cover_multiplicity,cover_multiplicity,
    signMultiplicity_comm rank,Bool.xor_comm a b]

theorem cover_comm (x y : GrothendieckRing (Cover C)) : Commute x y := by
  let := SimpleClass.fintype ℂ (Cover C)
  let b := simpleBasis (C := Cover C) ℂ
  have rows (i : SimpleClass (Cover C)) : LinearMap.mulLeft ℤ (b i) =
      LinearMap.mulRight ℤ (b i) := by
    apply b.ext
    intro j
    apply b.repr.injective
    ext l
    change b.repr (b i * b j) l = b.repr (b j * b i) l
    rw [simpleBasis_mul_coeff,simpleBasis_mul_coeff,cover_multiplicity_comm rank]
  have g : LinearMap.mulRight ℤ y = LinearMap.mulLeft ℤ y :=
    b.ext fun i => DFunLike.congr_fun (rows i) y
  exact DFunLike.congr_fun g x

end RankFive
end CatLib
