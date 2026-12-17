/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:19:34 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative
public import CatLib.TwoCategory.StateSum.Pivotal.WeakMateCoherence
public import CatLib.TwoCategory.StateSum.Pivotal.SplitLoop

/-! # Restricting a pivotal structure on the relative tensor of bimodules

The free bimodule gives a full tensor embedding. The regular bimodule,
the actual target of evaluation, provides the splitting in the trace
argument via the Drinfeld center.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Bimodules
open CategoryTheory Bicategory StateSum FiniteSemisimpleBimoduleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

/-- Restrict the planar adjunctions to the copy of `C` at the free bimodule. -/
def pivot {P : Planar (Bimodules k C)} (c : Compatible P) : PivotalStructure C := by
  let := (freeActionFullyFaithful k C).full
  let := (freeActionFullyFaithful k C).faithful
  exact c.restrict (freeAction k C)

/-- It suffices to impose the open laws at the free bimodule. The
restricted pivot then has equal left and right traces on all coupons. -/
theorem pivot_trace_spherical_at_free {P : Planar (Bimodules k C)} (c : Compatible P)
    (d : LoopDual (tensor k C) (unit k C) (free k C))
    (sR : Preserves P d.R) (sL : Preserves P d.L) (h : d.OpenRibbon P) :
    (pivot k C c).IsTraceSpherical := by
  let := (freeActionFullyFaithful k C).full
  let := (freeActionFullyFaithful k C).faithful
  let : d.CR.Linear k := by
    change (((d.dual.relativeTensorRight C).mapFunctor (free k C) (free k C)) ⋙
      postcomp _ d.ev).Linear k
    infer_instance
  exact (d.loopTurn h).restrict_spherical_of_split c sR sL k
    (fun v hv => split_to_regular_id k C v hv) (freeAction k C)

/-- Spherical descent for the relative Deligne tensor. -/
theorem pivot_trace_spherical (p : LoopPivotal (tensor k C) (unit k C)) :
    (pivot k C p.compatible).IsTraceSpherical :=
  pivot_trace_spherical_at_free k C p.compatible (p.fold (free k C))
    (p.right _) (p.left _) (p.ribbon _)

/-- A pivotal structure on the monoidal 2-category of bimodules
induces a spherical structure on the original fusion category. -/
theorem spherical (p : LoopPivotal (tensor k C) (unit k C)) : AdmitsSphericalStructure C :=
  ⟨_, (pivot_trace_spherical k C p).isSpherical⟩

end CatLib.TwoCategory.Bimodules
