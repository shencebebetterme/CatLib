/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:40:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FinitePeriods
public import CatLib.FusionCategory.Frobenius.MatchedGeometry

/-! # The geometric input using only finite disk pieces -/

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

open Boundary

/-- Geometry on finite blocks of any small braided model. We use
the pivot induced by its transported twist. No structure on the
ind-completion is part of this hypothesis. -/
def FiniteGeometry : Prop :=
  ∀ {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : FusionProduct ℂ M M ≌ C) [e.functor.Linear ℂ]
    [e.functor.Braided] [e.inverse.Braided],
  ∃ (D : Clutching (Ordered N)) (l : ℕ),
  ∀ (n : ℕ) (w : Fin n → SimpleClass M), (∀ i, l ≤ content w i) →
    (pull (coefficients M r w) (orderedMap N w)).ρ.IsSemisimpleRepresentation ∧
    Detects D (orderedMap N w) (coefficients M r w) ∧
    Disk.FinitePeriods (modelColors Q e (Fintype.equivFin (SimpleClass M)).symm)
      (pulledTwist e.inverse (reverseProductTwist ℂ M r)).toPivotal
      (pulledTwist e.inverse (reverseProductTwist ℂ M r))
      (content w ∘ (Fintype.equivFin (SimpleClass M)).symm)
      (onDiagonal M r w) D (orderedMap N w)

theorem matching_of_finite (h : FiniteGeometry M r) : MatchedGeometry M r := by
  obtain ⟨C,cat,fus,br,e,hl,⟨hb⟩,⟨hi⟩⟩ := exists_small_braided (FusionProduct ℂ M M)
  obtain ⟨D,l,data⟩ := h e
  let p := (pulledTwist e.inverse (reverseProductTwist ℂ M r)).toPivotal
  refine ⟨C,cat,fus,br,e,hl,hb,hi,p,D,l,?_⟩
  intro n w hw
  obtain ⟨ss,det,hp⟩ := data n w hw
  exact ⟨ss,det,Disk.matching _ _ _ _ _ _ _ hp⟩

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere

def FiniteDiskGeometry : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      FiniteGeometry M r

theorem matching_of_finite_disks (h : FiniteDiskGeometry) : PeriodMatching :=
  fun M _ _ _ r hr => matching_of_finite M r (h M r hr)

theorem central_bounds_of_finite_disks (eg : ConfigurationIntegrality) (h : FiniteDiskGeometry) :
    AllCentralBounds :=
  central_bounds_of_matching eg (matching_of_finite_disks h)

end CatLib.Frobenius.Palcoux
