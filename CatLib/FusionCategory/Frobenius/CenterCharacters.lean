/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:10:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DirectedInputs
public import CatLib.FusionCategory.Frobenius.DirectedBraids

/-! # High unit braid characters suffice for all central power bounds -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RecoupledCenter
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree BraidCoordinates Contraction DeligneTensorProduct NumberField
open scoped NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
  RigidForm.fusion RigidForm.rigid line_simple RecouplingPresentation.monoidal
  RecouplingPresentation.linear braiding braided fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)

open Alexander


omit [Fintype (SimpleClass C)] in
theorem of_characters (hc : HighUnitBraidCharacters ℂ P.form.Space) :
    DirectedInputs P p hp := ⟨hc,Alexander.directed_closure (ribbon P p hp)⟩

include hp in
theorem character_bounded (hc : HighUnitBraidCharacters ℂ P.form.Space) (V : C) :
    BoundedDiagonal p V (sumSquares p) :=
  directed_bounded P p hp (of_characters P p hp hc) V

def CenterCharacters : Prop :=
  ∀ (B : Type 1) [Category.{0} B] [FusionCategory ℂ B] [Fintype (SimpleClass B)],
    (∃ r : PivotalStructure B, r.IsSpherical) →
      HighUnitBraidCharacters ℂ
        (FusionCategory.recouplingPresentation ℂ (Center B)).form.Space

theorem directed_of_characters (h : CenterCharacters) : AllDirectedInputs :=
  fun B _ _ _ r hs => of_characters _ r hs (h B ⟨r,hs⟩)

theorem character_bounds (h : CenterCharacters) : AllCentralBounds :=
  directed_bounds (directed_of_characters h)

theorem character_divisibility (h : CenterCharacters) (A : Type*) [Category* A]
    [FusionCategory ℂ A] : Divisibility A :=
  directed_divisibility (directed_of_characters h) A

/-- The one-color case of the modular braid spectral assertion. -/
def ModularSpectrum : Prop :=
  ∀ (D : Type 1) [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    (r : RibbonStructure D), r.IsModular ℂ → MonochromaticBraidSpectrum ℂ D

theorem characters_of_modular (h : ModularSpectrum) : CenterCharacters := by
  rintro B _ _ _ ⟨r,hr⟩
  let Q := FusionCategory.recouplingPresentation ℂ (Center B)
  exact (highUnitBraidCharacters_iff ℂ).mpr
    (h Q.form.Space (ribbon Q r hr) (modular Q r hr))

end CatLib.Frobenius.RecoupledCenter
