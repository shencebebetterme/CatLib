/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:28:50 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TruncatedTensor
public import CatLib.CategoryTheory.Semisimple.TensorComparison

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

instance : Abelian Q := by
  letI : HasFiniteProducts Q :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (F)⟩
  exact abelianOfEquivalence (F)

instance : MonoidalPreadditive Q := monoidalPreadditive_of_faithful (F)
instance : MonoidalLinear k Q := MonoidalLinear.ofFaithful k (F)

theorem semisimple : ∀ X : Q, IsFiniteSemisimple X :=
  isFiniteSemisimple_of_equivalence (comparison hq) (GradedVec.semisimple k)

theorem split : IsSplit k Q := by
  intro X hX
  let := simple_obj (F) X
  obtain ⟨i,⟨e⟩⟩ := GradedVec.line_iso_simple k ((F).obj X)
  exact (bijective_algebraMap_end_map_iff k (F) (comparison hq).fullyFaithfulFunctor X).mp
    (bijective_algebraMap_end_of_iso e (GradedVec.line_scalars k i))

/-- The three surviving simples, labelled by highest weights 0, 1 and 2. -/
def simpleEquiv : Weight ≃ SimpleClass Q :=
  (Equiv.mk label weight weight_label label_weight).trans
    ((GradedVec.simpleClassEquiv k).trans (SimpleClass.equivOfEquivalence (comparison hq)).symm)

def repIso (a : Weight) : (simpleEquiv hq a).rep ≅ V hq a :=
  SimpleClass.mapRepIso (comparison hq).inverse (GradedVec.simpleClassEquiv k (label a)) ≪≫
    (comparison hq).inverse.mapIso (SimpleClass.repOfIso (GradedVec.line k (label a)) ≪≫
    (coordinates hq a).symm) ≪≫ (comparison hq).unitIso.symm.app _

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
