/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:23:12 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Dimension.GlobalDNumber
public import CatLib.FusionCategory.Center.GaloisColumns

/-! # Formal codegrees of self-dual spherical categories

A simultaneous Galois column realizes each ratio f/σ(f) as a character
value on an actual object. This proves Ostrik's d-number conclusion for
these codegrees and gives the coefficient tests for their minimal polynomials.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CatLib FusionCenter CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every value of a Grothendieck ring character is an algebraic integer. -/
theorem grothendieck_character_isIntegral (χ : GrothendieckRing C →+* ℂ) (x : GrothendieckRing C) :
    IsIntegral ℤ (χ x) := by
  let : Module.Finite ℤ (GrothendieckRing C) := Module.Finite.of_basis (simpleBasis (C := C) ℂ)
  exact (IsIntegral.of_finite ℤ x).map χ.toIntAlgHom

/-- Every character codegree of a spherical category with self-dual simples
generates a Galois-invariant principal ideal of algebraic integers. -/
theorem spherical_codegree_isDNumber (p : PivotalStructure C) (hs : p.IsSpherical)
    (sd : SelfDualSimples C) (χ : GrothendieckRing C →+* ℂ) : IsDNumber (codegree χ) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (CategoryTheory.Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center C))
  have int : IsIntegral ℤ (codegree χ) := IsIntegral.sum _ fun i _ => (grothendieck_character_isIntegral χ _).pow 2
  apply (isDNumber_iff_integral_ratios int).mpr
  intro σ
  obtain ⟨b,_,val⟩ := InducedUnit.exists_galois_column p hs sd σ.toRingEquiv
  exact (val χ) ▸ grothendieck_character_isIntegral χ (GrothendieckRing.of b.1.rep.1)

end CatLib
