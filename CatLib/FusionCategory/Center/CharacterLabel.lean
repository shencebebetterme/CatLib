/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:01:26 +08:00
-/
module

public import CatLib.FusionCategory.Center.LineCodegree
public import CatLib.FusionCategory.Center.SphericalCharacter
public import CatLib.FusionCategory.Center.RestrictionSpectrum

/-! # Distinguished simple labels of the induced unit for one-dimensional characters -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory InducedUnit CharacterProjector
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "V" => ribbonCenterOfSpherical ℂ p hs
local notation "L" => SimpleClass (Center C)

/-- The central classes of spherical characters, with their injectivity. -/
def characterLabel : R ↪ L where
  toFun := SphericalCharacter.centralClass p hs
  inj' := by
    intro χ ψ h
    have l := SphericalCharacter.line p hs χ
    rw [h] at l
    exact l.unique (SphericalCharacter.line p hs ψ)

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

theorem characterLabel_spec (χ : R) :
    twistScalar ℂ (V) (characterLabel p hs χ) = 1 ∧
    Restriction.vacuum (characterLabel p hs χ) = 1 ∧
    ∀ W : L, centerNormalizedS p (V) (characterLabel p hs χ) W =
      χ (GrothendieckRing.of W.rep.1) / dualCodegree χ := by
  have l : Line p (characterLabel p hs χ) χ := SphericalCharacter.line p hs χ
  obtain ⟨d,t⟩ := l.dimension_and_transfer hs
  refine ⟨inducedUnitSupport_twist p (V) (centerBraidingTwist_induced p) _ ?_,l.one,
    normalizedTransferCharacter p hs d t⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [Restriction.vacuum_induction,l.one]; exact one_ne_zero⟩

end CatLib.FusionCenter
