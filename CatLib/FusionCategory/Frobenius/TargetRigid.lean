/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:16:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TargetTags

/-! # Duals and traces on the marked target -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type 1} [Category.{0} C] {k : Type} [Field k] [FusionCategory k C]

namespace TargetTags
variable (P : TargetTags k C)

abbrev pivot (p : PivotalStructure C) : PivotalStructure (Obj P) :=
  P.presentation.pivot p

theorem trace (p : PivotalStructure C) {X : Obj P} (f : X ⟶ X) :
    comparisonTrace k (pivot P p).iso X f =
      comparisonTrace k p.iso ((eval P).obj X) ((eval P).map f) :=
  P.presentation.trace p f

theorem dual_mem {X : Obj P} (x : Word P X) : Word P (Xᘁ : Obj P) := by
  rw [← recover P x]
  exact word_mem P (P.dual (get P x))

end TargetTags
end CatLib.Frobenius
