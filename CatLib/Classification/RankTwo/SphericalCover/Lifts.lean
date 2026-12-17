/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.TensorCategory.Sphericalization.SphericalChannels
public import CatLib.Classification.RankTwo.Pivotal.Spherical

/-! # Normalized double-dual lifts in rank two -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.RankTwo

open CatLib CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- Over each simple object of a rank-two complex fusion category, every choice of
fourth-duality component has two normalized lifts. -/
theorem two_normalized_lifts {D : Type*} [Category* D] [FusionCategory ℂ D] [Fintype (SimpleClass D)] (h : Fintype.card (SimpleClass D) = 2)
    (X : D) [Simple X] (δ : X ≅ (doubleDual D).obj ((doubleDual D).obj X)) :
    ∃ f : NormalizedLift X δ, f ≠ f.opposite ∧ ∀ g, g = f ∨ g = f.opposite := by
  obtain ⟨i⟩ := object_selfDual ℂ h X
  obtain ⟨f⟩ := normalizedLift_exists δ (i ≪≫ (dualIso i).symm)
  exact ⟨f, f.opposite_ne.symm, f.eq_or_opposite⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

variable [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

include h in
/-- Every rank-two complex fusion category admits a natural isomorphism to its double dual. -/
theorem exists_natIso_doubleDual : Nonempty (𝟭 C ≅ doubleDual C) := by
  let e (i : SimpleClass C) := (object_selfDual ℂ h i.rep).some
  obtain ⟨p, _⟩ := exists_natIso_extending_simples ℂ (F := doubleDual C)
    (fun i => e i ≪≫ (dualIso (e i)).symm)
  exact ⟨p⟩

include h in
/-- Every natural fourth-duality isomorphism in rank two admits a natural normalized
double-duality isomorphism. -/
theorem exists_normalized_natIso_doubleDual (δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C) :
    ∃ p : 𝟭 C ≅ doubleDual C, ∀ X,
      p.hom.app X ≫ (doubleDual C).map (p.hom.app X) = δ.hom.app X := by
  choose s _ using fun i : SimpleClass C => two_normalized_lifts h i.rep (δ.app i.rep)
  obtain ⟨p, _, hp⟩ := exists_natIso_doubleDual_of_lifts δ s
  exact ⟨p, hp⟩

/-- Vanishing of all negative fusion multiplicities makes the selected simples tensor
closed. The pivotal structure constructed from them is spherical in rank two. -/
theorem spherical_of_vanishing_negative_channels {D : Type*} [Category* D] [FusionCategory ℂ D] [Fintype (SimpleClass D)] (h : Fintype.card (SimpleClass D) = 2)
    (δ : 𝟭 D ≅ doubleDual D ⋙ doubleDual D) (hδ : FourthDualTensorCompatible δ)
    (s : ∀ i : SimpleClass D, NormalizedLift i.rep (δ.app i.rep))
    (hz : ∀ i j l, Module.finrank ℂ ((channelOperator (s l)
      ((s i).tensor hδ (s j))).eigenspace (-1)) = 0) :
    ∃ p : PivotalStructure D, p.IsSpherical ∧ (∀ i, p.iso.hom.app i.rep = (s i).1.hom) := by
  obtain ⟨p, hp⟩ := pivotal_of_vanishing_negative_channels δ hδ s hz
  exact ⟨p, pivotal_is_spherical ℂ h p, hp⟩

end CatLib.RankTwo
