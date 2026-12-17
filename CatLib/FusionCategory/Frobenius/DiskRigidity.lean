/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:38:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskTests
public import CatLib.FusionCategory.Frobenius.PathGeometry

/-! # Explicit four-point tests for the diagonal representation

No clutching groups, path choices or attachment data enter the hypotheses.
The geometric questions are detection, semisimplicity and the two chamber relations.
-/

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

/-- Joint injectivity on first cohomology for the actual four-disk maps. -/
def DiskDetection : Prop :=
  ∀ b : cocycles₁ (coefficients M r w),
    Disk.AllSlices τ N b → H1π (coefficients M r w) b = 0

def ChamberRelations {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : FusionProduct ℂ M M ≌ C) [e.functor.Linear ℂ]
    [e.functor.Braided] [e.inverse.Braided] : Prop :=
  Disk.Relations (modelColors Q e τ) τ (pulledTwist e.inverse (reverseProductTwist ℂ M r))
    (onDiagonal M r w)
    (Disk.standardDisks Q e τ N (onDiagonal M r w) (project_action M r w) _
      (model_twist Q e τ _ (reverseProductTwist_colors ℂ M r)))
    (ribbonTwistLevel_pos r) (pulledTwist e.inverse (reverseProductTwist ℂ M r)).toPivotal

/-- The only choice of category is a small braided model for the diagonal colors. -/
def DiskGeometry : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : FusionCategory ℂ C) (_ : BraidedCategory C)
    (e : FusionProduct ℂ M M ≌ C) (_ : e.functor.Linear ℂ)
    (_ : e.functor.Braided) (_ : e.inverse.Braided) (l : ℕ),
  ∀ (n : ℕ) (w : Fin n → SimpleClass M), 5 ≤ n → (∀ i, l ≤ content w i) →
    DiskDetection M r w ∧ Disk.SliceSemisimple τ (onDiagonal M r w) ∧
    ChamberRelations M r w e

theorem high_of_disks (modular : r.IsModular ℂ) (h : DiskGeometry M r) :
    HighVanishing M r := by
  obtain ⟨C,cat,fus,br,e,hl,hb,hi,l,data⟩ := h
  let t := pulledTwist e.inverse (reverseProductTwist ℂ M r)
  let p := t.toPivotal
  obtain ⟨k,hk⟩ := diagonal_intervals M r (r.isMugerNondegenerate_of_isModular ℂ modular) e τ p
  refine ⟨max 5 (max l k),?_⟩
  intro n w hw
  have hu : content w (fusionUnitClass ℂ) ≤ n :=
    (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin n))
  have hn : 5 ≤ n := (le_max_left _ _).trans ((hw _).trans hu)
  obtain ⟨det,ss,rel⟩ := data n w hn (fun i =>
    (le_max_of_le_right (le_max_left _ _)).trans (hw i))
  have hξ := hk (content w ∘ τ)
    (fun i => (le_max_of_le_right (le_max_right _ _)).trans (hw (τ i)))
  have vanishes (x : H1 (coefficients M r w)) : x = 0 := by
    refine H1_induction_on x fun b => det b ?_
    exact Disk.restrict_trivial (modelColors Q e τ) τ t (onDiagonal M r w) _
      (ribbonTwistLevel_pos r) p
      (fun ξ => hξ ξ.integral ξ.support ξ.pentagon ξ.ordinary) ss rel b
  exact ⟨fun x y => (vanishes x).trans (vanishes y).symm⟩

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere

/-- Explicit geometric obligations for the diagonal words. -/
def DiskRigidity : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      DiskGeometry M r ∧ HighSemisimple M

theorem proposition41_of_disks (eg : ConfigurationIntegrality) (h : DiskRigidity) :
    Proposition41 := by
  apply highPure_iff.mp
  intro M _ _ _ _ r hr
  let : BraidedFusionCategory ℂ M := @BraidedFusionCategory.ofExisting ℂ _ M _ _ _
  obtain ⟨geo,ss⟩ := h M r hr
  exact high_characters M r eg (high_of_disks M r hr geo) ss

theorem central_bounds_of_disks (eg : ConfigurationIntegrality) (h : DiskRigidity) :
    AllCentralBounds :=
  central_bounds_of_proposition41 (proposition41_of_disks eg h)

end CatLib.Frobenius.Palcoux
