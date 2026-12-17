/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:16:50 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Monoidal actions as endofunctor-valued monoidal functors (EGNO 7.1.3)

For a left action, the composite corresponding to `X ⊗ Y` applies `Y` first.
Mathlib tensors endofunctors in diagrammatic order, so the target is the
monoidal opposite. Right actions need no reversal.

The inverse laws hold for the complete structures, including the unit and
tensor comparison maps. On the action side the only non-definitional field
is the simultaneous action on a pair of morphisms, determined by `actionHom_def`.
-/

@[expose] public section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite
attribute [local instance] endofunctorMonoidalCategory

variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]

private theorem leftAction_ext {a b : MonoidalLeftAction C M}
    (h : a.toMonoidalLeftActionStruct = b.toMonoidalLeftActionStruct) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem rightAction_ext {a b : MonoidalRightAction C M}
    (h : a.toMonoidalRightActionStruct = b.toMonoidalRightActionStruct) : a = b := by
  cases a
  cases b
  cases h
  rfl

open MonoidalLeftAction in
/-- EGNO 7.1.3. Left actions of `C` on `M` correspond to strong monoidal functors
to endofunctors with tensor product `(F ⊗ G)(m) = F(G(m))`. -/
def monoidalLeftActionEquiv :
    MonoidalLeftAction C M ≃ (Σ F : C ⥤ (M ⥤ M)ᴹᵒᵖ, F.Monoidal) where
  toFun a := by
    letI := a
    exact ⟨curriedActionMop C M, curriedActionMopMonoidal C M⟩
  invFun F := by
    letI := F.2
    exact actionOfMonoidalFunctorToEndofunctorMop F.1
  left_inv a := by
    let := a
    apply leftAction_ext C M
    refine congrArg (fun t => { a.toMonoidalLeftActionStruct with actionHom := t }) ?_
    funext X Y m n f g
    exact (actionHom_def f g).symm
  right_inv F := rfl

open MonoidalRightAction in
/-- The corresponding equivalence for right actions, with diagrammatic composition. -/
def monoidalRightActionEquiv :
    MonoidalRightAction C M ≃ (Σ F : C ⥤ M ⥤ M, F.Monoidal) where
  toFun a := by
    letI := a
    exact ⟨curriedAction C M, curriedActionMonoidal⟩
  invFun F := by
    letI := F.2
    exact actionOfMonoidalFunctorToEndofunctor F.1
  left_inv a := by
    let := a
    apply rightAction_ext C M
    refine congrArg (fun t => { a.toMonoidalRightActionStruct with actionHom := t }) ?_
    funext X Y m n f g
    exact (actionHom_def f g).symm
  right_inv F := rfl

end CatLib
