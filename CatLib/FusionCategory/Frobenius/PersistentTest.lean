/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:24:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FibonacciLoop

/-! # Keeping the chosen paths through the two covers and generation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter BalancedCover Tower IntrinsicSphericalization
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
variable {t : ℂ} {x y : SimpleClass C}
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts

def PersistentTest (t z : ℂ) : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [FusionCategory ℂ A] [Fintype (SimpleClass A)]
    [IsFusionCategory ℂ (Center A)] [Fintype (SimpleClass (Center A))]
    (p : PivotalStructure A) (hs : p.IsSpherical) (i : SimpleClass A),
    Persistent t i → ReachesLoop i → squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) = z → DegreeTwoCase p hs i

theorem four_mul_persistent (p : PivotalStructure C) (sd : x.rep ≅ x.repᘁ)
    (path : Persistent t x) (tail : ReachesLoop x)
    (test : PersistentTest t (squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x))) :
    IsIntegral ℤ (4 * (categoricalDimOfIso ℂ (simpleDoubleDualIso (C := C) ℂ) ^ 2 /
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x))) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  obtain ⟨b,hb⟩ := marked_lift p x
  rw [← signed_quotient_eq (simpleDoubleDualIso ℂ) x b]
  apply of_marked_subcategory (coverPivotal C) (coverPivotal_spherical C) _
    (signed_selfDual b x sd) hb
  intro S _ _ _ q hq y iso norm
  apply test _ q hq y ((path.cover b).restrict S iso.some) ((tail.cover b).restrict S iso.some)
  rw [norm,squaredNorm_eq_pivotal_sq _ (coverPivotal_spherical C),
    signed_square b x (simpleDoubleDualIso ℂ x)]

theorem sixteen_mul_persistent (sd : x.rep ≅ x.repᘁ) (path : Persistent t x) (tail : ReachesLoop x)
    (test : PersistentTest t (squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x))) :
    IsIntegral ℤ (16 * (categoricalDimOfIso ℂ (simpleDoubleDualIso (C := C) ℂ) ^ 2 /
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x))) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  have h := four_mul_persistent (coverPivotal C) (signed_selfDual false x sd).some
    (path.cover false) (tail.cover false) (by
      rw [squaredNorm_eq_pivotal_sq _ (coverPivotal_spherical C),
        signed_square false x (simpleDoubleDualIso ℂ x)]
      exact test)
  rw [signed_quotient_eq (simpleDoubleDualIso ℂ) x false,← mul_assoc] at h
  norm_num at h
  exact h

end CatLib.Frobenius.DeligneExchange
