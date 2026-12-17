/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:51:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskChambers
public import CatLib.FusionCategory.Frobenius.MatchedGeometry

/-! # The geometric input using one slice per partition -/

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

/-- One attachment per ordered decomposition, covering the four-point
slices up to conjugation. The choices must satisfy cyclic antisymmetry and the
pentagon for nonempty slots of the specified total content. -/
def TableGeometry : Prop :=
  ∀ {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : FusionProduct ℂ M M ≌ C) [e.functor.Linear ℂ]
    [e.functor.Braided] [e.inverse.Braided],
  ∃ (D : Clutching (Ordered N)) (l : ℕ),
  ∀ (n : ℕ) (w : Fin n → SimpleClass M), (∀ i, l ≤ content w i) →
    (pull (coefficients M r w) (orderedMap N w)).ρ.IsSemisimpleRepresentation ∧
    Detects D (orderedMap N w) (coefficients M r w) ∧
    ∃ L : Disk.Table (modelColors Q e (Fintype.equivFin (SimpleClass M)).symm)
      (pulledTwist e.inverse (reverseProductTwist ℂ M r))
      (content w ∘ (Fintype.equivFin (SimpleClass M)).symm)
      (onDiagonal M r w) D (orderedMap N w),
      L.Chambers (pulledTwist e.inverse (reverseProductTwist ℂ M r)).toPivotal
        (ribbonTwistLevel_pos r)

theorem ordered_of_tables (h : TableGeometry M r) :
    Geometry M r ∧ OrderedSemisimple M r := by
  obtain ⟨C,cat,fus,br,e,hl,⟨hb⟩,⟨hi⟩⟩ := exists_small_braided (FusionProduct ℂ M M)
  obtain ⟨D,l,data⟩ := h e
  let p := (pulledTwist e.inverse (reverseProductTwist ℂ M r)).toPivotal
  refine ⟨⟨C,cat,fus,br,e,hl,hb,hi,p,D,l,?_⟩,⟨l,fun n w hw => (data n w hw).1⟩⟩
  intro n w _ hw
  obtain ⟨ss,det,L,hL⟩ := data n w hw
  exact ⟨det,L.periods p (ribbonTwistLevel_pos r) det ss
    (L.coherent_of_chambers p (ribbonTwistLevel_pos r) hL)⟩

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere

def AttachmentGeometry : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      TableGeometry M r

theorem geometry_of_attachments (h : AttachmentGeometry) : OrderedGeometry :=
  fun M _ _ _ r hr => ordered_of_tables M r (h M r hr)

theorem central_bounds_of_attachments (eg : ConfigurationIntegrality) (h : AttachmentGeometry) :
    AllCentralBounds :=
  central_bounds_of_geometry eg (geometry_of_attachments h)

end CatLib.Frobenius.Palcoux
