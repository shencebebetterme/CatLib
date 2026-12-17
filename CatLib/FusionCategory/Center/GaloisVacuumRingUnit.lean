/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:08:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.DualCodegreeColumns
public import CatLib.FusionCategory.Center.GaloisModularRows
public import CatLib.FusionCategory.Center.RibbonGaloisSymmetry
public import CatLib.FusionRing.CharacterNorm

/-! # A Galois conjugate of the vacuum row gives an integral Grothendieck-ring unit -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "H" => centerNormalizedS p r
local notation "vac" => fusionUnitClass (C:=Center C) ℂ
include hs ht in
/-- The signed Galois permutation of central simples telescopes the product
of the squared Hopf-character values to one. Thus the Galois vacuum simple
is a unit in the integral Grothendieck ring of the center. -/
theorem galoisVacuum_isUnit_of_row (σ : ℂ ≃+* ℂ) (b : L)
    (row : ∀ i : L, H b i = σ (H vac i)) : IsUnit (GrothendieckRing.of b.rep) := by
  let := FusionCategory.ofExisting ℂ (Center C)
  let x := GrothendieckRing.of b.rep
  let χ := hopfLinkCharacter r
  let d (i : L) := H vac i
  obtain ⟨π,ε,sign,col⟩ := centerNormalizedS_galois_permutation p hs r ht σ
  have df (i : L) : d i = ribbonTrace ℂ r i.rep (𝟙 _) / D := by
    exact congrArg (· / D) (ModularDimension.sMatrix_vacuum r i)
  have d0 (i : L) : d i ≠ 0 :=
    (df i).symm ▸ div_ne_zero (ribbonDimension_ne_zero r i) (sphericalGlobalDimension_ne_zero p hs)
  have val (i : L) : χ i (x^2) = d (π i)^2 / d i^2 := by
    have ratio : χ i x = H b i / d i := by
      rw [hopfLinkCharacter_simple,sMatrix_swap r i b,df]
      change _ = (_ / D) / (_ / D)
      exact (div_div_div_cancel_right₀ (sphericalGlobalDimension_ne_zero p hs) _ _).symm
    rw [map_pow,ratio,row,col,div_pow,mul_pow]
    rcases sign i with s|s <;> simp [s,d]
  let B := simpleBasis (C:=Center C) ℂ
  have det : ((LinearMap.det (Algebra.lmul ℤ _ (x^2)) : ℤ) : ℂ) = 1 := by
    rw [det_lmul_eq_prod_characters B χ (centerHopfCharacter_bijective p hs r ht).1]
    simp only [val,Finset.prod_div_distrib,Equiv.prod_comp π (fun i => d i^2),
      div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero 2 (d0 i)))]
  let := Module.Free.of_basis B
  let := Module.Finite.of_basis B
  apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
  apply (Algebra.lmul_isUnit_iff (R:=ℤ)).mp
  apply (LinearMap.isUnit_iff_isUnit_det _).mpr
  rw [show LinearMap.det (Algebra.lmul ℤ _ (x^2)) = 1 by exact_mod_cast det]
  exact isUnit_one

include hs in
/-- For any spherical fusion category the same integral unit in its braided
center realizes the simultaneous codegree-ratio column on restriction. -/
theorem exists_galois_dualCodegree_unit (σ : ℂ ≃+* ℂ) :
    ∃ b : ↥(inducedUnitSupport (C := C)),
      HasTransferCharacter p b.1.rep (σ.toRingHom.comp (pivotalCharacter p)) ∧
      IsUnit (GrothendieckRing.of b.1.rep) ∧
      ∀ χ : GrothendieckRing C →+* ℂ,
        χ (GrothendieckRing.of b.1.rep.1) = dualCodegree χ / σ (dualCodegree χ) := by
  let s := ribbonCenterOfSpherical ℂ p hs
  let h : CenterTwistInducedBy p s.toBraidingTwist := centerBraidingTwist_induced p
  obtain ⟨b,dim,tr,col⟩ := exists_galois_dualCodegree_column_dimension p hs σ
  refine ⟨b,tr,galoisVacuum_isUnit_of_row p hs s h σ b.1 (fun i => ?_),col⟩
  have cg : codegree (σ.toRingHom.comp (pivotalCharacter p)) = σ D := by simp [codegree]
  have eq := galois_vacuum_entry p hs σ tr (cg ▸ dim) i
  change s.sMatrix ℂ b.1 i / D = σ (s.sMatrix ℂ vac i / D)
  rw [ModularDimension.sMatrix_vacuum,centerDimension_eq_pivotalDimension p s h]
  exact eq

end CatLib.InducedUnit
