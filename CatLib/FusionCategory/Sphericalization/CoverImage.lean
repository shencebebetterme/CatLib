/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:14:33 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignedSymmetries
public import CatLib.FusionCategory.Sphericalization.SignedInduction

/-! # Images of fusion subcategories under the spherical cover

The two lifts of a simple have opposite pivotal dimensions and the
same Frobenius–Perron dimension. A subcategory of the cover on which
a conjugate pivotal character realizes the Perron dimension can thus
surject on the simple labels only if that conjugate of the intrinsic
global dimension is the global Frobenius–Perron dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter CharacterProjector
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C

/-- The image on simple labels of a fusion subcategory of the cover. -/
def forgetClasses (S : ClosedSimpleClasses ℂ (D)) : ClosedSimpleClasses ℂ C := by
  refine ClosedSimpleClasses.ofTensorClosed ℂ (fun i => ∃ b, S.mem (simpleClasses C (b,i)))
    ⟨false,?_⟩ ?_
  · change S.mem (positiveClass C _)
    rw [positiveClass_unit]
    exact S.unit
  rintro i j l ⟨a,ha⟩ ⟨b,hb⟩ n
  suffices ∃ c : Bool, signMultiplicity C (a ^^ b ^^ c) i j l ≠ 0 by
    obtain ⟨c,hc⟩ := this
    refine ⟨c,S.mul _ _ _ ha hb ?_⟩
    rwa [fusionMultiplicity_congr ℂ (signedObjectIso C a i)
      (signedObjectIso C b j) (signedObjectIso C c l),cover_multiplicity]
  by_contra! z
  apply n
  rw [← signMultiplicity_add]
  cases a <;> cases b <;> simp_all

variable [Fintype (SimpleClass (Cover C))]

omit [Fintype (SimpleClass (Cover C))] in
theorem fusionFPDim_signed_lift (b : Bool) (i : I) :
    fusionFPDim ℂ (simpleClasses C (b,i)).rep = fusionFPDim ℂ i.rep := by
  let F : Cover C ⥤ C := SphericalCover.forget
    (SphericalCover.fourthSquare (comparison (C := C)))
  rw [fusionFPDim_iso ℂ (signedObjectIso C b i),
    ← fusionFPDim_map ℂ F (fun _ _ => Iso.refl _) (Iso.refl _)]
  cases b <;> rfl

local notation "P" => coverPivotal C
local notation "e" => signedDimensionCharacter C

theorem pivotalDimension_signed_lift_sq (b : Bool) (i : I) :
    pivotalDimension ℂ (P) (simpleClasses C (b,i)).rep ^ 2 = simpleDimension C i ^ 2 := by
  rw [← pivotalCharacter_of,GrothendieckRing.of_iso (signedObjectIso C b i),
    ← signedDimensionCharacter_pullback, RingHom.comp_apply,
    ← signedDimensionCharacter_apply C i,signedGrothendieckBasis_apply]
  cases b <;> simp [signedObject,signedQuotient_opposite]

variable (γ : ℂ ≃ₐ[ℚ] ℂ)
local notation "χ" => (γ.toRingHom.comp (pivotalCharacter (P)))
local notation "f" => fusionFPCharacter (C := Cover C) ℂ

theorem conjugate_eq_of_lifts
    (h : ∀ i : I, ∃ b, (χ) (GrothendieckRing.of (simpleClasses C (b,i)).rep) =
      ((f) (GrothendieckRing.of (simpleClasses C (b,i)).rep) : ℂ)) :
    γ (signedQuotientCodegree C (e)) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [signedDimensionCharacter_codegree C s,intrinsicDimension_eq_sum,
    fusionGlobalFPDim_eq_sum,map_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨b,hb⟩ := h i
  rw [RingHom.comp_apply,pivotalCharacter_of,fusionFPCharacter_of,fusionFPDim_signed_lift] at hb
  rw [← pivotalDimension_signed_lift_sq b i,map_pow,Complex.ofReal_pow]
  exact congrArg (· ^ 2) hb

end CatLib.BalancedCover
