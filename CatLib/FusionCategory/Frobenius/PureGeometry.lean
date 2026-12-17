/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:36:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutGeometry
public import CatLib.FusionCategory.Frobenius.SimpleSplitting

/-! # Separate the ordinary pure braid input from the two cohomological inputs -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter groupCohomology
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)
local notation "N" => ribbonTwistLevel r


theorem semisimple_of_pure (h : Disk.Slots.PureSplitting (FusionProduct ℂ M M)) :
    Disk.Cuts.Semisimple (coefficients M r w) :=
  Disk.Slots.cuts_of_pure Q (reverseProductTwist ℂ M r) N w (onDiagonal M r w)
    (reverseProductTwist_colors ℂ M r) (project_action M r w) h

/-- Only classes that already extend to the ambient colored group are tested. -/
def BoundaryDetection : Prop :=
  ∃ l : ℕ, ∀ (n : ℕ) (w : Fin n → SimpleClass M), 5 ≤ n → (∀ i, l ≤ content w i) →
    Disk.Cuts.BoundaryInjection (coefficients M r w)

/-- Simultaneous cyclic and pentagon identities for the descended periods. -/
def CoherentPeriods : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : FusionCategory ℂ C) (_ : BraidedCategory C)
    (e : FusionProduct ℂ M M ≌ C) (_ : e.functor.Linear ℂ)
    (_ : e.functor.Braided) (_ : e.inverse.Braided) (l : ℕ),
  ∀ (n : ℕ) (w : Fin n → SimpleClass M), 5 ≤ n → (∀ i, l ≤ content w i) →
    ChamberRelations M r w e

theorem cuts_of_pure (ss : Disk.Slots.PureSplitting (FusionProduct ℂ M M))
    (det : BoundaryDetection M r) (per : CoherentPeriods M r) : CutGeometry M r := by
  obtain ⟨a,ha⟩ := det
  obtain ⟨C,cat,fus,br,e,hl,hb,hi,b,hb'⟩ := per
  refine ⟨C,cat,fus,br,e,hl,hb,hi,max a b,?_⟩
  intro n w hn hw
  exact ⟨semisimple_of_pure M r w ss, ha n w hn (fun i => (le_max_left _ _).trans (hw i)),
    hb' n w hn (fun i => (le_max_right _ _).trans (hw i))⟩

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory DeligneTensorProduct Sphere FullFiber
attribute [local instance] fusionProductCategory reverseProductBraiding
set_option synthInstance.maxSize 4096

def PureSemisimplicity : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      Disk.Slots.PureSplitting (FusionProduct ℂ M M)

def BoundaryDetection : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      Sphere.BoundaryDetection M r

def CoherentPeriods : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      Sphere.CoherentPeriods M r

theorem central_bounds_of_pure_geometry (eg : ConfigurationIntegrality)
    (ss : PureSemisimplicity) (det : BoundaryDetection) (per : CoherentPeriods) :
    AllCentralBounds :=
  central_bounds_of_cuts eg fun M _ _ _ r hr =>
    Sphere.cuts_of_pure M r (ss M r hr) (det M r hr) (per M r hr)

end CatLib.Frobenius.Palcoux
