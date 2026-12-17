/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:45:08 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RepresentationLift
public import CatLib.FusionCategory.Dimension.RepresentationCodegree

/-! # All ordinary and signed formal codegrees in arbitrary rank

An irreducible representation of either multiplication table lifts to an
irreducible representation upstairs. The dual trace pairing and the Schur
operator both double. The undoubled Schur operator still acts integrally,
as a trace-weighted sum over the positive representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter RankFour.DualPairCover InducedUnit
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion coverFusionCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The usual trace formula for a formal codegree on a numbered or
unnumbered integral basis, including the representation dimension. -/
def tableCodegree {I : Type*} [Fintype I] (dual : I → I) (d : I → Module.End ℂ V) : ℂ :=
  (∑ i, LinearMap.trace ℂ V (d (dual i)) * LinearMap.trace ℂ V (d i)) / (Module.finrank ℂ V : ℂ)

section Pairing
variable [Fintype (SimpleClass (Cover C))] {signed : Bool} (d : SimpleClass C → Module.End ℂ V)
    (ρ : GrothendieckRing (Cover C) →+* Module.End ℂ V)
    (val : ∀ b i, ρ (GrothendieckRing.of (signedObject C b i)) = sectorSign signed b • d i)
include val

omit [FiniteDimensional ℂ V] in
private theorem pairing_twice {W : Type*} [AddCommGroup W] [Module ℂ W] (L : Module.End ℂ V →ₗ[ℂ] W) :
    (∑ k : SimpleClass (Cover C), LinearMap.trace ℂ V (ρ (GrothendieckRing.of (fusionDualClass ℂ k).rep)) •
      L (ρ (GrothendieckRing.of k.rep))) =
    (∑ i, LinearMap.trace ℂ V (d (fusionDualClass ℂ i)) • L (d i)) +
    (∑ i, LinearMap.trace ℂ V (d (fusionDualClass ℂ i)) • L (d i)) := by
  let e := simpleClasses C
  have row (b i) : ρ (GrothendieckRing.of (e (b,i)).rep) = sectorSign signed b • d i :=
    (congrArg ρ (GrothendieckRing.of_iso (signedObjectIso C b i))).trans (val b i)
  have dual (b i) : ρ (GrothendieckRing.of (fusionDualClass ℂ (e (b,i))).rep) =
      sectorSign signed b • d (fusionDualClass ℂ i) := by
    let X := (e (b,i)).rep
    let g : (fusionDualClass ℂ (e (b,i))).rep ≅ (Xᘁ : Cover C) := @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
    let f := g ≪≫ (dualIso (signedObjectIso C b i)).symm ≪≫ (signedObjectDual C b i).symm
    exact (congrArg ρ (GrothendieckRing.of_iso f)).trans (val b _)
  rw [←e.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  cases signed <;> simp [row,dual,sectorSign]

omit [FiniteDimensional ℂ V] in
theorem representationCodegree_lift_value :
    representationCodegree ρ = 2 * tableCodegree (fusionDualClass ℂ) d := by
  have h := pairing_twice d ρ val (LinearMap.trace ℂ V)
  simp only [smul_eq_mul] at h
  rw [representationCodegree,tableCodegree,h,add_div,two_mul]

end Pairing

/-- Every formal codegree of either sector is a d-number and divides the
intrinsic dimension in the algebraic integers. The representation may
have any positive dimension and the simples may have arbitrary duals. -/
theorem sectorCodegree_conditions [Nontrivial V]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (signed : Bool) (d : SimpleClass C → Module.End ℂ V) (unit : d (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, d i*d j = ∑ l,
      (if signed then signedCoefficient C i j l else (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ)) • d l)
    (irr : ∀ W : Submodule ℂ V, (∀ i v, v ∈ W → d i v ∈ W) → W=⊥ ∨ W=⊤) :
    let h := tableCodegree (fusionDualClass ℂ) d
    IsDNumber h ∧ IsIntegral ℤ (categoricalDimOfIso ℂ s / h) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let p := coverPivotal C
  have hs := coverPivotal_spherical C
  let h := tableCodegree (fusionDualClass ℂ) d
  obtain ⟨ρ,val⟩ := sectorRepresentation_lift signed d unit prod
  have irreducible := irreducible_lift d irr ρ val
  have doubled : representationCodegree ρ = 2*h := representationCodegree_lift_value d ρ val
  obtain ⟨Y,hY⟩ := spherical_representationCodegree_quotient_dimension p hs ρ irreducible
  rw [globalPivotalDimension_twice C p (coverPivotal_dimension C) s, doubled,
    mul_div_mul_left _ _ (two_ne_zero : (2:ℂ) ≠ 0)] at hY
  refine ⟨?_,hY ▸ pivotalDimension_isIntegral ℂ p Y⟩
  let c (i : SimpleClass C) := LinearMap.trace ℂ V (d (fusionDualClass ℂ i))
  let A := ∑ i, c i • d i
  have schur := representationSchur_eq_codegree_smul p hs ρ irreducible
  have pair := pairing_twice d ρ val (LinearMap.id : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V)
  simp only [LinearMap.id_apply] at pair
  rw [pair,doubled,two_mul,add_smul] at schur
  change A+A = h • (1 : Module.End ℂ V) + h • 1 at schur
  have eq : A = h • (1 : Module.End ℂ V) := by
    have cancel := congrArg ((2:ℂ)⁻¹ • ·) schur
    simpa only [←two_smul ℂ,smul_smul,←mul_assoc,inv_mul_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0),one_mul,one_smul] using cancel
  have pos (i : SimpleClass C) : ρ (GrothendieckRing.of (positive C i)) = d i := by
    simpa [signedObject,sectorSign] using val false i
  let : Module.Finite ℤ (GrothendieckRing (Cover C)) := Module.Finite.of_basis (simpleBasis (C := Cover C) ℂ)
  have integrals (i : SimpleClass C) : IsIntegral ℤ (d i) := by
    rw [← pos]
    exact (IsIntegral.of_finite ℤ _).map ρ.toIntAlgHom
  have intA : IsIntegral ℤ A := by
    have q := integral_weighted_representation ρ c
      (fun i => integral_trace_of_integral_endomorphism (integrals (fusionDualClass ℂ i)))
      (fun i => GrothendieckRing.of (positive C i))
    simpa only [pos] using q
  have int : IsIntegral ℤ h := by
    apply integral_of_eigenvalue_of_integral_endomorphism intA
    obtain ⟨v,nv⟩ := exists_ne (0 : V)
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨?_,nv⟩
    rw [Module.End.mem_eigenspace_iff,eq]
    rfl
  have dn := spherical_representationCodegree_isDNumber p hs ρ irreducible
  have ratios := (isDNumber_iff_integral_ratios dn.choose).mp dn
  apply (isDNumber_iff_integral_ratios int).mpr
  intro σ
  simpa only [doubled,map_mul,map_ofNat,mul_div_mul_left _ _ (two_ne_zero : (2:ℂ) ≠ 0)] using ratios σ

end CatLib.IntrinsicSphericalization
