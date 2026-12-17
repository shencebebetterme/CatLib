/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:02:45 +08:00
-/
module

public import CatLib.FusionCategory.Center.DualCodegreeColumns
public import CatLib.FusionCategory.Sphericalization.GaloisComparison
public import CatLib.FusionCategory.Sphericalization.BalancedSignedRing

/-! # Galois comparison on the intrinsic spherical cover -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter CharacterProjector
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center

/-- A one-dimensional character and the positive character on the same
Galois column compare the ratios of their formal codegrees. -/
theorem galois_dualCodegree_ratio_le {A : Type*} [Category* A] [FusionCategory ℂ A]
    [Fintype (SimpleClass A)] [IsFusionCategory ℂ (Center A)] [Fintype (SimpleClass (Center A))]
    (p : PivotalStructure A) (hs : p.IsSpherical)
    (χ : GrothendieckRing A →+* ℂ) (f : GrothendieckRing A →+* ℝ)
    (hf : ∀ i : SimpleClass A, 0 < f (GrothendieckRing.of i.rep)) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    let F := Complex.ofRealHom.comp f
    (dualCodegree χ / τ (dualCodegree χ)).re ≤ (dualCodegree F / τ (dualCodegree F)).re := by
  intro F
  obtain ⟨b,_,ev⟩ := InducedUnit.exists_galois_dualCodegree_column p hs τ.toRingEquiv
  have h := re_character_le_positive χ f hf b.1.rep.1
  change (χ _).re ≤ (F (GrothendieckRing.of b.1.rep.1)).re at h
  simpa only [ev,AlgEquiv.coe_toRingEquiv] using h

/-- One induced-unit constituent detects equality in every character–Perron Galois
ratio bound. Equality holds exactly when its restriction belongs to the character
equality subcategory. -/
theorem exists_galois_ratio_equality_column {A : Type*} [Category* A] [FusionCategory ℂ A]
    [Fintype (SimpleClass A)] [IsFusionCategory ℂ (Center A)] [Fintype (SimpleClass (Center A))]
    (p : PivotalStructure A) (hs : p.IsSpherical) (τ : ℂ ≃+* ℂ) :
    ∃ b : ↥(inducedUnitSupport (C := A)),
      InducedUnit.HasTransferCharacter p b.1.rep (τ.toRingHom.comp (pivotalCharacter p)) ∧
      ∀ (χ : GrothendieckRing A →+* ℂ) (f : GrothendieckRing A →+* ℝ)
        (hf : ∀ i : SimpleClass A, 0 < f (GrothendieckRing.of i.rep)),
        let F := Complex.ofRealHom.comp f
        (dualCodegree χ / τ (dualCodegree χ)).re = (dualCodegree F / τ (dualCodegree F)).re ↔
          (characterEqualityClasses χ f hf).property b.1.rep.1 := by
  obtain ⟨b, transfer, ev⟩ := InducedUnit.exists_galois_dualCodegree_column p hs τ
  refine ⟨b, transfer, fun χ f hf => ?_⟩
  intro F
  rw [← ev χ, ← ev F]
  exact (re_character_eq_positive_iff χ f hf _).trans (characterEqualityClasses_property χ f hf _).symm

namespace IntrinsicSphericalization
open BalancedCover
open scoped CatLib.BalancedCover.Cover
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- For any complex fusion category, the Galois ratio of its intrinsic global
dimension is bounded by that of its Frobenius–Perron dimension. The numerator
on the intrinsic side can be any chosen Galois conjugate. -/
theorem intrinsic_galois_ratio_le (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (γ τ : ℂ ≃ₐ[ℚ] ℂ) :
    let E := categoricalDimOfIso ℂ s
    let D := (fusionGlobalFPDim (C:=C) ℂ : ℂ)
    (γ E / τ (γ E)).re ≤ (D / τ D).re := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let : Finite (SimpleClass (Center (Cover C))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover C)))
  let p := coverPivotal C
  let S := γ.toRingEquiv.toRingHom.comp (pivotalCharacter p)
  obtain ⟨f,hf⟩ := exists_positive_grothendieck_character (C:=Cover C)
  let F := Complex.ofRealHom.comp f
  have cs : dualCodegree S = 2 * γ (categoricalDimOfIso ℂ s) := by
    rw [show dualCodegree S = _ from InducedUnit.dualCodegree_conjugate_pivotal p (coverPivotal_spherical C) γ.toRingEquiv,
      globalPivotalDimension_twice C p (coverPivotal_dimension C) s, map_mul, map_ofNat]
    rfl
  have cf : dualCodegree F = 2 * (fusionGlobalFPDim (C:=C) ℂ : ℂ) := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←globalFPDim_twice C,ModularDimension.globalFPDim_of_character f hf]
    simp [F,dualCodegree,ModularDimension.character_rightDual f hf,pow_two]
  have h := galois_dualCodegree_ratio_le p (coverPivotal_spherical C) S f hf τ
  change (dualCodegree S / τ (dualCodegree S)).re ≤ (dualCodegree F / τ (dualCodegree F)).re at h
  simpa [cs,cf,map_ofNat,mul_div_mul_left] using h

end IntrinsicSphericalization
end CatLib
