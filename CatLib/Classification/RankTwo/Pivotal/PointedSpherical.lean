/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity
public import CatLib.FusionCategory.Pointed.Spherical
public import CatLib.Classification.RankTwo.Center.InductionGram
public import CatLib.FusionCategory.Dimension.RankTwo

/-! # Pointedness and sphericality for the zero rank-two coefficient

When the nonunit generator squares to the unit, every simple is invertible.
The spherical pivot of a pointed category then gives dimension one on both simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo

open CatLib.FusionCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

export CatLib (pointed_spherical)

omit [Fintype (SimpleClass C)] in
/-- In a complex fusion category, a simple lift with scalar trace one is unique. -/
theorem simpleLift_eq_of_trace_one {X : C} [Simple X] (f g : X ≅ (doubleDual C).obj X)
    (hf : quantumDimension ℂ f.hom = 1) (hg : quantumDimension ℂ g.hom = 1) : f.hom = g.hom :=
  FusionCenter.simpleLift_eq_of_trace_one ℂ f g hf hg

/-- When the coefficient of the nonunit is zero, its tensor square is
isomorphic to the tensor unit in the category itself. -/
theorem Presentation.nonunit_square_unit (P : Presentation ℂ C) (hn : P.n = 0) :
    Nonempty (P.x.rep ⊗ P.x.rep ≅ 𝟙_ C) := by
  classical
  let T := P.x.rep ⊗ P.x.rep
  let u := fusionUnitClass (C := C) ℂ
  have hc := (P.coordinates T).symm
  change _ = P.ringEquiv.symm (GrothendieckRing.of (P.x.rep ⊗ P.x.rep)) at hc
  rw [GrothendieckRing.of_tensor, ← P.generator, ← map_mul, RingEquiv.symm_apply_apply,
    QuadraticAlgebra.omega_mul_omega_eq_mk] at hc
  have hu : Module.finrank ℂ (u.rep ⟶ T) = 1 := by
    have he : (Module.finrank ℂ (u.rep ⟶ T) : ℤ) = 1 := congrArg QuadraticAlgebra.re hc
    exact_mod_cast he
  have hx : Module.finrank ℂ (P.x.rep ⟶ T) = 0 := by
    have he : (Module.finrank ℂ (P.x.rep ⟶ T) : ℤ) = P.n := congrArg QuadraticAlgebra.im hc
    rw [hn] at he
    exact_mod_cast he
  obtain ⟨e⟩ := iso_of_simple_multiplicities ℂ T u (by
    intro i
    rcases P.labels i with rfl | rfl
    · simpa [u] using hu
    · simpa [u, P.ne_unit] using hx)
  exact ⟨e ≪≫ fusionUnitClassRepIso ℂ⟩

/-- A rank-two category with zero coefficient is pointed. -/
theorem Presentation.pointed_of_zero (P : Presentation ℂ C) (hn : P.n = 0) :
    IsPointedTensorCategory (C := C) := by
  obtain ⟨sq⟩ := P.nonunit_square_unit hn
  intro X hX
  let e := (SimpleClass.repOfIso X).symm
  rcases P.labels (SimpleClass.of X) with he | he
  · let w := e ≪≫ eqToIso (congrArg SimpleClass.rep he) ≪≫ fusionUnitClassRepIso ℂ
    exact ⟨𝟙_ C, ⟨(ρ_ X) ≪≫ w⟩, ⟨(λ_ X) ≪≫ w⟩⟩
  · let w := e ≪≫ eqToIso (congrArg SimpleClass.rep he)
    let t := (w ⊗ᵢ w) ≪≫ sq
    exact ⟨X, ⟨t⟩, ⟨t⟩⟩

/-- Every weakly integral rank-two category is pointed and admits a spherical
structure with all simple dimensions equal to one. -/
theorem weaklyIntegral_spherical (hr : Fintype.card (SimpleClass C) = 2)
    (h : IsWeaklyIntegralFusion (C := C) ℂ) :
    IsPointedTensorCategory (C := C) ∧
      ∃ p : PivotalStructure C, p.IsSpherical ∧ ∀ (X : C) [Simple X], pivotalDimension ℂ p X = 1 := by
  obtain ⟨x, f, hx, hf⟩ := weaklyIntegral_classification ℂ hr h
  obtain ⟨P⟩ := nonempty_presentation ℂ C hr
  obtain rfl := (P.labels x).resolve_left hx
  let Q : Presentation ℂ C := { P with n := 0, ringEquiv := f, generator := hf }
  have hp := Q.pointed_of_zero rfl
  exact ⟨hp, pointed_spherical hp⟩

end CatLib.RankTwo
