/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:28:50 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TruncatedTensor
public import CatLib.CategoryTheory.Semisimple.TensorComparison
public import CatLib.CategoryTheory.Semisimple.SchurEquivalence

/-! # Simple objects and classification at level two -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CategoryTheory Limits MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)

namespace Summand

local notation "Q" => Quotient hq
local notation "F" => Equivalence.functor (comparison hq)

instance : Abelian Q := (generators hq).additiveAbelian

instance : MonoidalPreadditive Q := monoidalPreadditive_of_faithful (F)
instance : MonoidalLinear k Q := MonoidalLinear.ofFaithful k (F)

theorem semisimple : ∀ X : Q, IsFiniteSemisimple X :=
  (generators hq).additiveSemisimple

theorem split : IsSplit k Q := (generators hq).additiveSplit

/-- The three surviving simples, labelled by highest weights 0, 1 and 2. -/
def simpleEquiv : Weight ≃ SimpleClass Q :=
  weights.trans (generators hq).simpleClassEquiv

def repIso (a : Weight) : (simpleEquiv hq a).rep ≅ V hq a :=
  (generators hq).simpleClassRepIso (label a) ≪≫
    eqToIso (congrArg (V hq) (weight_label a))

end Summand

/-- The nonpointed case of EGNO 9.14.9, in the tensor-generated presentation
of the level-two quantum trace quotient. -/
theorem prime_square_quotient [IsAlgClosed k] {C : Type*} [CategoryTheory.Category.{0} C]
    [FusionCategory k C] {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^2 : ℕ) : ℝ)) :
    IsPointedTensorCategory (C := C) ∨
      (p = 2 ∧ ∃ (r : k) (hr : IsPrimitiveRoot r 8) (E : C ≌ Summand.Quotient hr),
        Nonempty E.functor.Monoidal ∧ E.functor.Linear k) := by
  rcases prime_square hp dim with h | ⟨two,r,hr,E,⟨mon⟩,lin⟩
  · exact Or.inl h
  exact Or.inr ⟨two,r,hr,E.trans (Summand.comparison hr).symm,⟨inferInstanceAs
    (E.functor ⋙ (Summand.comparison hr).inverse).Monoidal⟩,
    inferInstanceAs ((E.functor ⋙ (Summand.comparison hr).inverse).Linear k)⟩

end CatLib.VerlindeTwo
