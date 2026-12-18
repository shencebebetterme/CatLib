/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:37:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointMass
public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionCategory.Sphericalization.LiftFieldMembership
public import CatLib.FusionCategory.Sphericalization.SignedCharacterProjector
public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber
public import CatLib.FusionCategory.Frobenius.Statements

/-! # Orbit sums of intrinsic squared norms

Compute the weights using signed simple lifts. The orbits themselves
are taken in the ordinary, unsigned fusion table of the base category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory Limits FusionCenter BalancedCover IntrinsicSphericalization
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ

theorem sign_reciprocity (a i j : SimpleClass C) (b : Bool) :
    signMultiplicity C b (fusionDualClass ℂ a) j i = signMultiplicity C b a i j := by
  have eq : fusionMultiplicity ℂ (signedObject C false (fusionDualClass ℂ a))
      (signedObject C b j) (signedObject C false i) =
      fusionMultiplicity ℂ (signedObject C false a) (signedObject C false i) (signedObject C b j) := by
    let X := signedObject C false a
    let Y := signedObject C b j
    let Z := signedObject C false i
    let : Simple Z := Simple.of_iso (signedObjectIso C false i).symm
    refine (fusionMultiplicity_congr ℂ (signedObjectDual C false a) (Iso.refl _) (Iso.refl _)).trans ?_
    exact (simple_hom_finrank_swap ℂ Z ((Xᘁ) ⊗ Y)).trans
      (tensorLeftHomLinearEquiv ℂ Y X (Xᘁ) Z).finrank_eq
  rw [cover_multiplicity,cover_multiplicity] at eq
  cases b <;> exact eq

theorem norm_eq (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (i : SimpleClass C) :
    squaredNormOfIso ℂ (s i) = simpleDimension C i ^ 2 := by
  rw [squaredNormOfIso_independent ℂ (s i) (BalancedCover.comparison.app i.rep)]
  exact squaredNorm_of_balanced ℂ (BalancedCover.balanced_simple i.rep)

theorem signed_weights : Weights (B) (simpleDimension C) (fun a i j => (signedCoefficient C a i j : ℂ)) where
  nonzero i := by
    let s := simpleDoubleDualIso (C := C) ℂ
    obtain ⟨r,hr,h⟩ := squaredNormOfIso_positive s i
    rw [norm_eq C s i] at h
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0)] at h
    exact (Complex.ofReal_ne_zero.mpr hr.ne') h.symm
  support a i j z := by
    intro h
    change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ a * fusionClassBasis ℂ i) j = 0 at h
    rw [fusionClassBasis_mul_coeff] at h
    have b := (signedCoefficient_bounds C a i j).1
    have t : signedCoefficient C a i j = 0 := abs_nonpos_iff.mp (by omega)
    exact z (by simp [t])
  row a i := (simpleDimension_product C a i).symm
  col a j := by
    have eq (i) : signedCoefficient C a i j = signedCoefficient C (fusionDualClass ℂ a) j i := by
      unfold signedCoefficient
      rw [sign_reciprocity C a i j false, sign_reciprocity C a i j true]
    simp_rw [eq]
    rw [← simpleDimension_product,simpleDimension_dual]

def piece (n : ℕ) (x : SimpleClass C) := orbit (B) ((B).upperCentralSeries n) x

def weight (n : ℕ) (x : SimpleClass C) := mass (simpleDimension C) (piece C n x)

/-- Every orbit of every term of the upper central series has intrinsic
mass dividing the global dimension with a natural number quotient. -/
theorem global_eq (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (n : ℕ) (x : SimpleClass C) :
    ∃ m : ℕ, categoricalDimOfIso ℂ s = (m : ℂ) * weight C n x := by
  rw [intrinsicDimension_eq_sum C s]
  exact tower_mass (signed_weights C) (fusionBasedRingData_isFusion (C := C) ℂ).2 x n

end CatLib.Frobenius.Tower
