/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:07:43 +08:00
-/
module

import CatLib.FusionCategory.Morita.BrauerPicardPasting

/-! Pasting and reversing comparisons preserve the actual bimodule
equivalences on the edges as well as all reassociation constraints. -/

open CategoryTheory CatLib CatLib.BrauerPicard
universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {I : Type w} [Category.{v} I]
    {x y z : (pentagon k B).Diagram I}
    (a : Comparison x.toDiagramFrame y) (b : Comparison y.toDiagramFrame z)

example {i j : I} (f : i ⟶ j) : (a.trans b).J f = (a.J f).trans (b.J f) := rfl

example {i j : I} (f : i ⟶ j) : a.symm.J f = (a.J f).symm := rfl

example (ha : a.Intertwines) (hb : b.Intertwines) : (a.trans b).Intertwines :=
  (a.trans b).pull_eq_iff.mp
    ((a.trans_pull b (b.pull_eq_iff.mpr hb)).trans (a.pull_eq_iff.mpr ha))

example (ha : a.Intertwines) : a.symm.Intertwines :=
  a.symm.pull_eq_iff.mp (a.symm_pull (a.pull_eq_iff.mpr ha))
