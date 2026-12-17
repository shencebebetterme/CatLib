/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:24:13 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedCharactersExist
public import CatLib.FusionCategory.Center.InducedUnitCharacters
public import CatLib.FusionCategory.Sphericalization.Rules
public import CatLib.FusionRing.CharacterCompleteness

/-! # Constituents associated to a partial family of characters -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
open CharacterProjector CatLib.SelfDualSphericalization
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Any distinct collection of characters of a self-dual fusion category,
including a partial character table, gives distinct simples in the induced unit.
Their dimensions are the global dimension divided by their formal codegrees.
Their underlying functionals realize the character values under transfer. -/
theorem constituents_with_transfer_of_selfDual_characters {ι : Type*} (p : PivotalStructure C)
    (hs : p.IsSpherical) (sd : SelfDualSimples C) (χ : ι → GrothendieckRing C →+* ℂ)
    (inj : Function.Injective χ) :
    ∃ b : ι ↪ ↥(inducedUnitSupport (C := C)), ∀ t,
      pivotalDimension ℂ p (b t).1.rep.1 =
        (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / codegree (χ t) ∧
      HasTransferCharacter p (b t).1.rep (χ t) := by
  let := FusionCategory.ofExisting ℂ C
  classical
  have comm (i j l : SimpleClass C) : fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep :=
    (fusionMultiplicity_swap_last _ _ _ (sd i).some).trans
      ((fusionMultiplicity_swap_outer _ _ _ (sd l).some).trans
      (fusionMultiplicity_swap_last _ _ _ (sd j).some))
  obtain ⟨ξ,diff⟩ := exists_full_character_family p comm
  have injective : Function.Injective ξ := by
    intro i j same
    by_contra ne
    obtain ⟨l,d⟩ := diff i j ne
    exact d (DFunLike.congr_fun same _)
  have sur := characters_exhaustive (simpleBasis (C := C) ℂ) ξ injective rfl
  have dual (i j : SimpleClass C) : ξ i (GrothendieckRing.of (j.repᘁ : C)) = ξ i (GrothendieckRing.of j.rep) :=
    congrArg (ξ i) (GrothendieckRing.of_iso (sd j).some.symm)
  have nz (i : SimpleClass C) : codegree (ξ i) ≠ 0 := by
    have pos := (codegree_positive (ξ i) (dual i)).1
    intro eq
    rw [eq,Complex.zero_re] at pos
    exact lt_irrefl _ pos
  obtain ⟨f,hf⟩ := constituents_with_transfer_of_characters p hs comm ξ rfl dual diff nz
  choose g eq using fun t => sur (χ t)
  have gi : Function.Injective g := fun i j h => inj ((eq i).symm.trans ((congrArg ξ h).trans (eq j)))
  refine ⟨(⟨g,gi⟩ : ι ↪ SimpleClass C).trans f.toEmbedding,fun t => ?_⟩
  simpa [eq] using hf (g t)

/-- Distinct characters index distinct constituents, with dimensions given
by their formal codegrees. -/
theorem constituents_of_selfDual_characters {ι : Type*} (p : PivotalStructure C)
    (hs : p.IsSpherical) (sd : SelfDualSimples C) (χ : ι → GrothendieckRing C →+* ℂ)
    (inj : Function.Injective χ) :
    ∃ b : ι ↪ ↥(inducedUnitSupport (C := C)), ∀ t,
      pivotalDimension ℂ p (b t).1.rep.1 =
        (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / codegree (χ t) := by
  obtain ⟨b,hb⟩ := constituents_with_transfer_of_selfDual_characters p hs sd χ inj
  exact ⟨b,fun t => (hb t).1⟩

end CatLib.InducedUnit

