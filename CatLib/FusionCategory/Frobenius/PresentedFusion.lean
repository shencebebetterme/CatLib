/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:26:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PresentedWords

/-! # Fusion structure on presented sums and its pivotal trace -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C]
open scoped MonoidalCategory
namespace Presentations
variable (P : Presentations k L)

abbrev pivot (p : PivotalStructure C) : PivotalStructure (Obj P) :=
  P.presentation.pivot p

theorem trace (p : PivotalStructure C) {X : Obj P} (f : X ⟶ X) :
    comparisonTrace k (pivot P p).iso X f =
      comparisonTrace k p.iso ((eval P).obj X) ((eval P).map f) :=
  P.presentation.trace p f

end Presentations
end CatLib.Frobenius.FusionTree
