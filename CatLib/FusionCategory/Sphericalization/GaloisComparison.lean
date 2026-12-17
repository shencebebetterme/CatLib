/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:23:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.GaloisColumns
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.FusionCategory.Dimension.CharacterEquality
public import CatLib.FusionCategory.Sphericalization.CodegreeQuotient
public import CatLib.FusionCategory.Sphericalization.Dimension

/-! # Galois comparison of the ordinary and signed global dimensions

The simultaneous central-induction column gives equation (3.4) of
Dong–Palcoux–Plessis in any rank with self-dual simples.
-/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter SelfDualSphericalization CharacterProjector
open scoped Classical CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false



/-- Evaluate the same induced-unit constituent under a complex character
and the positive character. This compares the two formal codegree ratios. -/
theorem galois_codegree_ratio_le {A : Type*} [Category* A] [FusionCategory ℂ A]
    [Fintype (SimpleClass A)] [IsFusionCategory ℂ (Center A)] [Fintype (SimpleClass (Center A))]
    (p : PivotalStructure A) (hs : p.IsSpherical) (sd : SelfDualSimples A)
    (χ : GrothendieckRing A →+* ℂ) (f : GrothendieckRing A →+* ℝ)
    (hf : ∀ i : SimpleClass A,0<f (GrothendieckRing.of i.rep)) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    let F := Complex.ofRealHom.comp f
    (codegree χ / τ (codegree χ)).re ≤ (codegree F / τ (codegree F)).re := by
  intro F
  obtain ⟨b,_,ev⟩ := InducedUnit.exists_galois_column p hs sd τ.toRingEquiv
  have h := re_character_le_positive χ f hf b.1.rep.1
  change (χ _).re ≤ (F (GrothendieckRing.of b.1.rep.1)).re at h
  simpa only [ev,AlgEquiv.coe_toRingEquiv] using h

namespace SelfDualSphericalization
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
local instance : Fintype (SimpleClass (Cover sd)) := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)

/-- Equation (3.4) for any conjugate of the signed dimension and the
positive Frobenius–Perron character of the base. -/
theorem sphericalization_galois_ratio_le (γ τ : ℂ ≃ₐ[ℚ] ℂ) :
    let E := signedSquaredDimension sd
    let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
    (γ E / τ (γ E)).re ≤ (D / τ D).re := by
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  let p := coverPivotal sd
  let S := γ.toRingEquiv.toRingHom.comp (pivotalCharacter p)
  obtain ⟨f,hf⟩ := exists_positive_grothendieck_character (C:=Cover sd)
  let F := Complex.ofRealHom.comp f
  have cs : codegree S=2*γ (signedSquaredDimension sd) := by
    have c := cover_dimension_eq_twice sd
    simp only [S,codegree,RingHom.comp_apply,pivotalCharacter_of]
    change (∑ i : SimpleClass (Cover sd),γ (pivotalDimension ℂ p i.rep)^2)=_
    simpa only [p,map_mul,map_ofNat,map_pow,map_sum] using congrArg γ c
  have cf : codegree F=2*(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←globalFPDim_twice sd,ModularDimension.globalFPDim_of_character f hf]
    simp [F,codegree]
  have h := galois_codegree_ratio_le p (coverPivotal_spherical sd) (fun i => cover_selfDual sd i.rep) S f hf τ
  change (codegree S / τ (codegree S)).re ≤ (codegree F / τ (codegree F)).re at h
  simpa [cs,cf,map_ofNat,mul_div_mul_left] using h

end SelfDualSphericalization
end CatLib
