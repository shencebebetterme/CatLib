/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:10:25 +08:00
-/
module

public import CatLib.Classification.BraidedModels
public import CatLib.FusionCategory.Grothendieck.RealizationUniverses

/-! # Changing universes in a family of braided models

Transport the displayed braiding and ribbon structure with the marked
tensor equivalence. Both object and morphism universes can be chosen
independently above the universe of the scalar field. A complete,
separated list of braided models remains complete and separated.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 780000
universe u v w u' v'
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}

/-- Reuse a family of representatives in the new universes. -/
theorem BraidedModels.resize {I : Type*}
    {P : I → RibbonRealization.{max u' w,max v' w,w} k h} (M : BraidedModels P) :
    BraidedModels (fun i => RibbonRealization.resize.{u,v} (P i)) where
  cover Q := by
    obtain ⟨i,⟨e⟩⟩ := M.cover (BraidedRealization.resize.{u',v'} Q)
    exact ⟨i,⟨((BraidedRealization.resizeEquivalence.{u',v'} Q).symm.trans e).trans
      (BraidedRealization.resizeEquivalence.{u,v} (P i).toBraidedRealization).symm⟩⟩
  separate i j := by
    rintro ⟨e⟩
    exact M.separate i j ⟨((BraidedRealization.resizeEquivalence.{u,v}
      (P i).toBraidedRealization).symm.trans e).trans
      (BraidedRealization.resizeEquivalence.{u,v} (P j).toBraidedRealization)⟩

end CatLib.FusionTable
