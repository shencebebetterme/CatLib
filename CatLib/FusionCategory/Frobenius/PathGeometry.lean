/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:15:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskPaths
public import CatLib.FusionCategory.Frobenius.TableGeometry

/-! # The group and chamber inputs on diagonal blocks -/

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
local notation "τ" => Equiv.symm (Fintype.equivFin (SimpleClass M))

abbrev PathData (P : Clutching (Ordered N)) :=
  Disk.Paths τ (projection N (stabilizer w)) P (orderedMap N w)

/-- The colored action really is the diagonal braid action in disk coordinates. -/
theorem project_action (g : stabilizer w) (v : space Q w) :
    onDiagonal M r w (projection N (stabilizer w) g) v = v ≫ coloredMove Q w g := rfl

def diagonalTable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : FusionProduct ℂ M M ≌ C) [e.functor.Linear ℂ]
    [e.functor.Braided] [e.inverse.Braided]
    {P : Clutching (Ordered N)} (L : PathData M r w P) :
    Disk.Table (modelColors Q e τ) (pulledTwist e.inverse (reverseProductTwist ℂ M r))
      (content w ∘ τ) (onDiagonal M r w) P (orderedMap N w) :=
  Disk.fromPaths Q e τ (projection N _) (onDiagonal M r w) (project_action M r w)
    _ (model_twist Q e τ _ (reverseProductTwist_colors ℂ M r)) L

/-- The same paths can be used in every small model. The pure group
part concerns the two loops and coverage of the slices. -/
def PathGeometry : Prop :=
  ∃ (P : Clutching (Ordered N)) (l : ℕ),
  ∀ (n : ℕ) (w : Fin n → SimpleClass M), (∀ i, l ≤ content w i) →
    (pull (coefficients M r w) (orderedMap N w)).ρ.IsSemisimpleRepresentation ∧
    Detects P (orderedMap N w) (coefficients M r w) ∧
    ∃ L : PathData M r w P,
    ∀ {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
      (e : FusionProduct ℂ M M ≌ C) [e.functor.Linear ℂ]
      [e.functor.Braided] [e.inverse.Braided],
      (diagonalTable M r w e L).Chambers
        (pulledTwist e.inverse (reverseProductTwist ℂ M r)).toPivotal (ribbonTwistLevel_pos r)

theorem table_of_paths (h : PathGeometry M r) : TableGeometry M r := by
  obtain ⟨P,l,h⟩ := h
  intro C _ _ _ e _ _ _
  refine ⟨P,l,?_⟩
  intro n w hw
  obtain ⟨ss,det,L,ok⟩ := h n w hw
  exact ⟨ss,det,diagonalTable M r w e L,ok e⟩

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere

def DiskPaths : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      PathGeometry M r

theorem attachments_of_paths (h : DiskPaths) : AttachmentGeometry :=
  fun M _ _ _ r hr => table_of_paths M r (h M r hr)

theorem central_bounds_of_paths (eg : ConfigurationIntegrality) (h : DiskPaths) :
    AllCentralBounds :=
  central_bounds_of_attachments eg (attachments_of_paths h)

end CatLib.Frobenius.Palcoux
