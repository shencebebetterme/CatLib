/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:25:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumTensor
public import CatLib.FusionCategory.ObjectPresentation

/-! # Keeping the chosen word presentation on each object

Evaluation is a fully faithful, essentially surjective strict tensor
functor. The section only specifies default presentations, including
one for the tensor unit. Products use the actual input presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C]

structure Presentations (k : Type) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] (L : I → C) where
  frame : ∀ X, SumFrame L X

namespace Presentations

variable (P : Presentations k L)

/-- Products remember both input frames. The unit and the two duals
use the chosen frames. -/
def presentation : ObjectPresentation k C where
  Label := SumFrame L
  choose := P.frame
  unit := P.frame _
  tensor := SumFrame.tensor
  right _ := P.frame _
  left _ := P.frame _

abbrev Obj := P.presentation.Obj
abbrev eval := P.presentation.eval
abbrev tag (X : C) (x : SumFrame L X) : Obj P := P.presentation.tag X x
abbrev layout (x : Obj P) : SumFrame L ((eval P).obj x) := P.presentation.label x
abbrev equivalence := P.presentation.equivalence

theorem eval_tensor {X Y U V : Obj P} (f : X ⟶ Y) (g : U ⟶ V) :
    (eval P).map (f ⊗ₘ g) = (eval P).map f ⊗ₘ (eval P).map g :=
  P.presentation.eval_tensor f g

end Presentations
end CatLib.Frobenius.FusionTree
