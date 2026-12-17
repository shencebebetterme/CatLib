/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:04:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskRigidity
public import CatLib.FusionCategory.Frobenius.CutSemisimple

/-! # The geometric obligations as restrictions to interval subgroups -/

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


local notation "τ" => Equiv.symm (Fintype.equivFin (SimpleClass M))

/-- One representation on all the groups of interval twists suffices.
Only restrictions of global classes enter the boundary condition. -/
def CutGeometry : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : FusionCategory ℂ C) (_ : BraidedCategory C)
    (e : FusionProduct ℂ M M ≌ C) (_ : e.functor.Linear ℂ)
    (_ : e.functor.Braided) (_ : e.inverse.Braided) (l : ℕ),
  ∀ (n : ℕ) (w : Fin n → SimpleClass M), 5 ≤ n → (∀ i, l ≤ content w i) →
    Disk.Cuts.Semisimple (coefficients M r w) ∧
    Disk.Cuts.BoundaryInjection (coefficients M r w) ∧ ChamberRelations M r w e

theorem disks_of_cuts (h : CutGeometry M r) :
    DiskGeometry M r ∧ HighSemisimple M := by
  obtain ⟨C,cat,fus,br,e,hl,hb,hi,l,data⟩ := h
  constructor
  · refine ⟨C,cat,fus,br,e,hl,hb,hi,l,?_⟩
    intro n w hn hw
    obtain ⟨ss,inj,rel⟩ := data n w hn hw
    exact ⟨Disk.Cuts.detect τ (by omega) (ribbonTwistLevel_pos r) inj ss.lifting,
      Disk.Cuts.Semisimple.slices τ (onDiagonal M r w) ss,rel⟩
  · apply colored_semisimple M r
    refine ⟨max 5 l,?_⟩
    intro n w hw
    have hu : content w (fusionUnitClass ℂ) ≤ n :=
      (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin n))
    have hn : 5 ≤ n := (le_max_left _ _).trans ((hw _).trans hu)
    let : FiniteDimensional ℂ (coefficients M r w) :=
      inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ (space Q w)))
    exact (data n w hn (fun i => (le_max_right _ _).trans (hw i))).1.ordered

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere

def CutRigidity : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      CutGeometry M r

theorem disk_rigidity_of_cuts (h : CutRigidity) : DiskRigidity :=
  fun M _ _ _ r hr => disks_of_cuts M r (h M r hr)

theorem central_bounds_of_cuts (eg : ConfigurationIntegrality) (h : CutRigidity) :
    AllCentralBounds :=
  central_bounds_of_disks eg (disk_rigidity_of_cuts h)

end CatLib.Frobenius.Palcoux
