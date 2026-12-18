/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:19:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.GaloisColumns
public import CatLib.FusionCategory.Center.DualCodegreeColumns
public import CatLib.FusionCategory.Dimension.PositiveCharacter
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity

/-! # Galois columns above the tensor unit

When an automorphism fixes the Frobenius–Perron global dimension, its
Galois column contains one unit and has Frobenius–Perron dimension one.
Consequently the transfer eigenfunctional is itself an isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open FusionCenter CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem functional_iso_of_positive_dimension_one (χ : GrothendieckRing C →+* ℝ)
    (pos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep)) {X : C}
    (one : χ (GrothendieckRing.of X) = 1) {f : X ⟶ 𝟙_ C} (nf : f ≠ 0) : IsIso f := by
  classical
  let u := fusionUnitClass (C := C) ℂ
  let e : u.rep ≅ 𝟙_ C := fusionUnitClassRepIso ℂ
  let m (i : SimpleClass C) := Module.finrank ℂ (i.rep ⟶ X)
  let d (i : SimpleClass C) := χ (GrothendieckRing.of i.rep)
  have du : d u = 1 := by
    change χ (GrothendieckRing.of u.rep) = 1
    rw [GrothendieckRing.of_iso e, GrothendieckRing.of_unit, map_one]
  have fu : f ≫ e.inv ≠ 0 := by
    intro z
    apply nf
    simpa using congrArg (· ≫ e.hom) z
  have mu : 0 < m u := by
    rw [show m u = Module.finrank ℂ (X ⟶ u.rep) from simple_hom_finrank_swap ℂ u.rep X]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, fu⟩
  have total : ∑ i, (m i : ℝ)*d i = 1 := by
    rw [GrothendieckRing.of_eq_sum_simples ℂ X] at one
    simpa [m, d, zsmul_eq_mul] using one
  let b (i : SimpleClass C) : ℝ := if i=u then 1 else 0
  have le (i : SimpleClass C) : b i ≤ (m i : ℝ)*d i := by
    by_cases h : i=u
    · subst i
      simpa [b,du] using (show (1:ℝ) ≤ m u by exact_mod_cast mu)
    · simpa [b,h] using mul_nonneg (Nat.cast_nonneg (m i)) (pos i).le
  have sum : ∑ i, b i = ∑ i, (m i : ℝ)*d i := by simp [b,total]
  have weight i := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp sum i (Finset.mem_univ i)
  obtain ⟨v⟩ := iso_of_simple_multiplicities ℂ X u (fun i => by
    by_cases h : i=u
    · subst i
      simpa [b,du,m] using (weight u).symm
    · have z : (m i : ℝ)*d i = 0 := by simpa [b,h] using (weight i).symm
      simpa [h,m] using (mul_eq_zero.mp z).resolve_right (pos i).ne')
  let : Simple X := Simple.of_iso v
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  exact (isIso_iff_nonzero f).mpr nf

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- A Galois automorphism fixing the global Frobenius–Perron dimension has
a central lift of the unit that realizes its conjugate pivotal character. -/
theorem exists_galois_unit_of_fixed_fp (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃+* ℂ)
    (fixD : σ (fusionGlobalFPDim (C := C) ℂ : ℂ) = (fusionGlobalFPDim (C := C) ℂ : ℂ)) :
    ∃ b : ↥(inducedUnitSupport (C := C)), ∃ e : b.1.rep.1 ≅ 𝟙_ C,
      ∀ X : C, transfer p X b.1.rep e.hom = σ (pivotalDimension ℂ p X) • e.hom := by
  let := FusionCategory.ofExisting ℂ C
  obtain ⟨χ, pos⟩ := exists_positive_grothendieck_character (C := C)
  let ψ := Complex.ofRealHom.comp χ
  have cd : dualCodegree ψ = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
    rw [ModularDimension.globalFPDim_of_character χ pos]
    simp [dualCodegree,ψ,ModularDimension.character_rightDual χ pos,pow_two]
  have nz : dualCodegree ψ ≠ 0 := fun z => (dualCodegree_positive ψ).ne' (congrArg Complex.re z)
  obtain ⟨b, ⟨f, nf, val⟩, col⟩ := exists_galois_dualCodegree_column p hs σ
  have one := col ψ
  rw [← cd] at fixD
  rw [fixD, div_self nz] at one
  let := functional_iso_of_positive_dimension_one χ pos (Complex.ofReal_injective one) nf
  exact ⟨b, asIso f, fun X => by simpa using val X⟩

theorem exists_galois_unit (p : PivotalStructure C) (hs : p.IsSpherical)
    (sd : SelfDualSimples C) (σ : ℂ ≃+* ℂ)
    (fixD : σ (fusionGlobalFPDim (C := C) ℂ : ℂ) = (fusionGlobalFPDim (C := C) ℂ : ℂ)) :
    ∃ b : ↥(inducedUnitSupport (C := C)), ∃ e : b.1.rep.1 ≅ 𝟙_ C,
      ∀ X : C, transfer p X b.1.rep e.hom = σ (pivotalDimension ℂ p X) • e.hom := by
  have _ := sd
  exact exists_galois_unit_of_fixed_fp p hs σ fixD

end CatLib.InducedUnit
