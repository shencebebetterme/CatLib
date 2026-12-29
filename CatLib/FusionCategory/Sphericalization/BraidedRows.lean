/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:42:24 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BraidedPairs
public import CatLib.FusionCategory.Sphericalization.BalancedCentralSign
public import CatLib.FusionCategory.Sphericalization.SignedGaloisUnits
public import CatLib.FusionCategory.Sphericalization.LiftFieldMembership
public import CatLib.FusionCategory.Center.PairedTransfer

/-!
# Signed rows for a nondegenerate braided fusion category

Paired lifts in the center of the normalized sphericalization give the
signed transfer characters. The unnormalized matrix is symmetric before
making any pivotal choice on the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C

open GrothendieckRing InducedUnit FusionCenter.Restriction
local notation "P" => coverPivotal C
local notation "J" => SimpleClass (Center (D))
variable (nd : IsMugerNondegenerate C)

theorem positive_simple (i : I) : Simple (positive C i) := Simple.of_iso (positiveRepIso C i).symm

theorem signedLabel_vacuum (i : I) : vacuum (signedLabel nd i) = 1 := by
  rw [vacuum_eq]
  exact (Linear.homCongr ℂ (Iso.refl _) ((Center.forget (D)).mapIso
    (signedLabelIso nd i))).finrank_eq.trans (signedPair_vacuum i)

variable [Fintype (SimpleClass (Cover C))]

/-- The character of the line over the paired central label. -/
def pairCharacter (i : I) : GrothendieckRing (D) →+* ℂ :=
  (line_exists (P) (signedLabel nd i) (signedLabel_vacuum nd i)).choose

theorem pairCharacter_line (i : I) : Line (P) (signedLabel nd i) (pairCharacter nd i) :=
  (line_exists (P) (signedLabel nd i) (signedLabel_vacuum nd i)).choose_spec

theorem pairCharacter_injective : Function.Injective (pairCharacter nd) := by
  let := SimpleClass.fintype ℂ (Center (D))
  intro i j eq
  have l := pairCharacter_line nd i
  rw [eq] at l
  exact signedLabel_injective nd (l.constituent (coverPivotal_spherical C) (pairCharacter_line nd j))

/-- The unnormalized signed S matrix. -/
def signedS (i j : I) : ℂ :=
  pairCharacter nd i (of (positive C j)) * simpleDimension C i

attribute [local instance] positive_simple

theorem signedS_symm (i j : I) : signedS nd i j = signedS nd j i := by
  let := SimpleClass.fintype ℂ (Center (D))
  have h (a b : I) := paired_link (coverPivotal_spherical C) (pairCharacter_line nd a)
    (signedLabelIso nd a) (positive C b)
  have dim (a : I) : pivotalDimension ℂ (P) (positive C a) = simpleDimension C a :=
    coverPivotal_dimension C _
  unfold signedS
  rw [← dim,← dim]
  exact (h i j).trans ((sMatrix_swap _ _ _).trans (h j i).symm)

def positiveUnitIso : positive C (fusionUnitClass ℂ) ≅ 𝟙_ (D) :=
  SphericalCover.isoMk (fusionUnitClassRepIso ℂ) ((comparison (C := C)).hom.naturality _)

theorem pairCharacter_unit (i : I) :
    pairCharacter nd i (of (positive C (fusionUnitClass ℂ))) = 1 := by
  rw [of_iso positiveUnitIso,of_unit,map_one]

theorem signedS_unit (i : I) : signedS nd i (fusionUnitClass ℂ) = simpleDimension C i := by
  rw [signedS,pairCharacter_unit,one_mul]

theorem pairCharacter_sign (i : I) : pairCharacter nd i (signClass C) = -1 := by
  let := SimpleClass.fintype ℂ (Center (D))
  let t : ((BalancedCover.simpleClasses C) (true,fusionUnitClass ℂ)).rep ≅ signObject C :=
    signedObjectIso C true _ ≪≫ oppositeIso C positiveUnitIso
  let : Simple (signObject C) := Simple.of_iso t.symm
  have h : Centralizes (positive C i) (signObject C) := by
    apply Subtype.ext
    exact Centralizes.unit_right i.rep
  exact (paired_of_centralizes (coverPivotal_spherical C) (pairCharacter_line nd i)
    (signedLabelIso nd i) _ h).trans (signObject_dimension C)

open CentralInvolution

/-- A complete signed character table, indexed by the underlying simple objects. -/
def signedCharacter (i : I) : signedGrothendieckRing C →+* ℂ :=
  (quotientLift (signClass C + 1) (pairCharacter nd i).toIntAlgHom (by
    change pairCharacter nd i _ = 0
    rw [map_add,map_one,pairCharacter_sign,neg_add_cancel])).toRingHom

theorem signedCharacter_pullback (i : I) :
    (signedCharacter nd i).comp (quotientMap (signClass C + 1)) = pairCharacter nd i :=
  RingHom.ext fun _ => rfl

theorem signedCharacter_bijective : Function.Bijective (signedCharacter nd) := by
  have inj : Function.Injective (signedCharacter nd) := by
    intro i j eq
    apply pairCharacter_injective nd
    rw [← signedCharacter_pullback,← signedCharacter_pullback,eq]
  exact ⟨inj,characters_exhaustive (signedGrothendieckBasis C) _ inj rfl⟩

def signedRow (i j : I) : ℂ := signedCharacter nd i (signedGrothendieckBasis C j)

theorem signedRow_pair (i j : I) :
    signedRow nd i j = pairCharacter nd i (of (positive C j)) := by
  rw [signedRow,signedGrothendieckBasis_apply]
  rfl

theorem signedRow_unit (i : I) : signedRow nd i (fusionUnitClass ℂ) = 1 :=
  (signedRow_pair nd _ _).trans (pairCharacter_unit nd _)

theorem signedS_row (i j : I) : signedS nd i j = signedRow nd i j * simpleDimension C i := by
  rw [signedRow_pair,signedS]

theorem signedRow_vacuum (i : I) : signedRow nd (fusionUnitClass ℂ) i = simpleDimension C i := by
  simpa [signedS_row,simpleDimension_unit] using
    (signedS_symm nd (fusionUnitClass ℂ) i).trans (signedS_unit nd i)

theorem signedRow_mul (a i j : I) :
    signedRow nd a i * signedRow nd a j =
      ∑ l, (signedCoefficient C i j l : ℂ) * signedRow nd a l := by
  unfold signedRow
  rw [← map_mul, signedGrothendieckBasis_mul, map_sum]
  simp only [zsmul_eq_mul, map_mul, map_intCast]

open scoped ComplexConjugate

theorem signedRow_dual (i j : I) : signedRow nd i (fusionDualClass ℂ j) = conj (signedRow nd i j) := by
  let a := BalancedCover.simpleClasses C (false,j)
  let e : a.rep ≅ positive C j := positiveRepIso C j
  let g := signedObjectDual C false j ≪≫ dualIso e
  rw [signedRow_pair,signedRow_pair,← of_iso e,← character_dual_eq_conjugate]
  exact congrArg (pairCharacter nd i) (of_iso g)

theorem signedRow_integral (i j : I) : IsIntegral ℤ (signedRow nd i j) := by
  rw [signedRow_pair]
  exact grothendieck_character_isIntegral _ _

theorem pairCharacter_signed (i j : I) (b : Bool) :
    pairCharacter nd i (of ((BalancedCover.simpleClasses C) (b,j)).rep) =
      SphericalCover.signScalar b * signedRow nd i j := by
  rw [of_iso (signedObjectIso C b j),signedRow_pair]
  cases b
  · simp [signedObject,SphericalCover.signScalar]
  · rw [show signedObject C true j = opposite C (positive C j) from rfl,← signClass_mul,
      map_mul,pairCharacter_sign]
    rfl

end CatLib.IntrinsicSphericalization
