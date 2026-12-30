/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:59:35 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Splitting
public import CatLib.CategoryTheory.Linear.ScaleIso

/-! # Two independent gauges on the non-vacuum summands of YY -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open Limits TensorRightComparison
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}

namespace Splitting
variable (S : Splitting A Y) (s t : ℂˣ)

/-- Rescale the two non-vacuum embeddings, leaving the vacuum fixed. -/
def rescale : Splitting A Y :=
  { S with square := S.square ≪≫
    (biprod.mapIso (biprod.mapIso (Iso.refl _) (scaleIsoByUnit s (Iso.refl _)))
      (scaleIsoByUnit t (Iso.refl _))).symm }

theorem rescale_vacuum :
    (S.rescale s t).diagram.unit.i = S.diagram.unit.i := by
  simp [diagram,retract,vacuum,rescale,biprod.mapIso]

theorem rescale_single :
    (S.rescale s t).diagram.single.i = (s : ℂ) • S.diagram.single.i := by
  simp [diagram,retract,single,rescale,biprod.mapIso,scaleIsoByUnit,Linear.smul_comp,smul]

theorem rescale_mixed :
    (S.rescale s t).diagram.mixed.i = (t : ℂ) • S.diagram.mixed.i := by
  simp [diagram,retract,mixed,rescale,biprod.mapIso,scaleIsoByUnit,Linear.smul_comp,smul]

theorem rescale_cup :
    (S.rescale s t).diagram.cup.i = S.diagram.cup.i := rfl
theorem rescale_fork :
    (S.rescale s t).diagram.fork.i = S.diagram.fork.i := rfl
theorem rescale_pass :
    (S.rescale s t).diagram.pass.hom = S.diagram.pass.hom := rfl

theorem rescale_central {z : ℂ} (H : S.diagram.Central z) :
    (S.rescale s t).diagram.Central z := by
  constructor
  · exact H.vacuum
  · exact H.split
  · simp only [rescale_vacuum,rescale_pass,H.double]
  · simp only [rescale_single,rescale_pass,Functor.whiskerLeft_smul,Functor.whiskerRight_smul,
      Linear.smul_comp,Linear.comp_smul,H.trivalent]
  · simp only [rescale_cup,rescale_mixed,rescale_pass,Functor.whiskerLeft_smul,
      Functor.whiskerRight_smul,Linear.smul_comp,Linear.comp_smul,H.scalar]
    rw [smul_comm]
  · simp only [rescale_fork,rescale_mixed,rescale_pass,Functor.whiskerLeft_smul,
      Functor.whiskerRight_smul,Linear.smul_comp,Linear.comp_smul,H.edge]
    rw [smul_comm]

end Splitting

end CatLib.RankFour.AdjointE8
