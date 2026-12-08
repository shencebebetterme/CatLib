module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Center.PrimitiveCharacter
public import CatLib.FusionCategory.Dimension.CodegreeDNumber

/-! # D-numbers for arbitrary one-dimensional characters

No commutativity or self-duality of the fusion ring is needed. The
character sum uses the basis element dual to each label. Its image is
simple by primitivity in the full transfer algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open FusionCenter CharacterProjector InducedUnit
open scoped ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem character_dual_eq_conjugate (χ : GrothendieckRing C →+* ℂ) (i : SimpleClass C) :
    χ (GrothendieckRing.of (i.repᘁ : C)) = conj (χ (GrothendieckRing.of i.rep)) := by
  let d (j : SimpleClass C) := χ (GrothendieckRing.of j.rep)
  have one : d (fusionUnitClass ℂ) = 1 := by
    dsimp only [d]
    rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ), GrothendieckRing.of_unit, map_one]
  have prod (j k) : d j*d k = ∑ l, (fusionMultiplicity ℂ j.rep k.rep l.rep : ℂ)*d l := by
    dsimp only [d]
    rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMultiplicity,zsmul_eq_mul]
  let := simple_rightDual ℂ i.rep
  exact (congrArg χ (GrothendieckRing.of_iso (SimpleClass.repOfIso (i.repᘁ : C)))).symm.trans
    (fusionCharacter_dual_conj d one prod i)

/-- The conjugate pivotal character singles out a central simple for every
spherical complex fusion category. -/
theorem exists_pivotal_galois_constituent (p : PivotalStructure C) (hs : p.IsSpherical) (σ : ℂ ≃+* ℂ) :
    let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
    ∃ B : Center C, Simple B ∧ HasTransferCharacter p B (σ.toRingHom.comp (pivotalCharacter p)) ∧
      pivotalDimension ℂ p B.1 = D / σ D := by
  classical
  let := fusionCategory_center ℂ C
  intro D
  let ψ := σ.toRingHom.comp (pivotalCharacter p)
  have dual (i : SimpleClass C) : ψ (GrothendieckRing.of (i.repᘁ : C)) = ψ (GrothendieckRing.of i.rep) := by
    apply congrArg σ
    simp only [pivotalCharacter_of]
    exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm
  have cd : dualCodegree ψ = σ D := by
    unfold dualCodegree
    simp only [dual]
    simp [ψ,D,pow_two]
  have nz : dualCodegree ψ ≠ 0 := cd ▸ (map_ne_zero σ).mpr (sphericalGlobalDimension_ne_zero p hs)
  simpa only [cd] using primitive_character_constituent p hs ψ ψ dual nz

/-- Every one-dimensional complex character of the Grothendieck ring of a
spherical fusion category has d-number formal codegree, using the full
duality pairing. -/
theorem spherical_dualCodegree_isDNumber (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : GrothendieckRing C →+* ℂ) : IsDNumber (dualCodegree χ) := by
  classical
  let := fusionCategory_center ℂ C
  have int : IsIntegral ℤ (dualCodegree χ) := IsIntegral.sum _ fun i _ =>
    (grothendieck_character_isIntegral χ _).mul (grothendieck_character_isIntegral χ _)
  apply (isDNumber_iff_integral_ratios int).mpr
  intro σ
  by_cases nz : dualCodegree χ = 0
  · simpa only [nz,zero_div] using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  let ξ := (starRingEnd ℂ).comp χ
  obtain ⟨A,sa,⟨f,nf,ef⟩,da⟩ := primitive_character_constituent p hs χ ξ (character_dual_eq_conjugate χ) nz
  obtain ⟨B,sb,⟨g,ng,eg⟩,db⟩ := exists_pivotal_galois_constituent p hs σ.toRingEquiv
  let := sa
  let := sb
  have eq := transfer_evaluation_symmetry p A B nf ng (ef B.1) (eg A.1)
  change pivotalDimension ℂ p A.1 = D / dualCodegree χ at da
  change pivotalDimension ℂ p B.1 = D / σ D at db
  change _ * _ = σ ((pivotalCharacter p) (GrothendieckRing.of A.1)) * _ at eq
  rw [pivotalCharacter_of, db, da, map_div₀] at eq
  have nD : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  have val : ξ (GrothendieckRing.of B.1) = dualCodegree χ / σ (dualCodegree χ) := by
    field_simp [nz,nD] at eq ⊢
    exact eq
  exact val ▸ grothendieck_character_isIntegral ξ _

end CatLib
