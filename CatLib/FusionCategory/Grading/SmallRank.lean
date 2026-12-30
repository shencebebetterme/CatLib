/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:36:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TrivialOfCenter
import CatLib.GroupTheory.TwoPrimeSolvable
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-! # Triviality of the universal grading in small rank

The only positive integers below sixty with more than two distinct prime
factors are 30 and 42. Both are squarefree, so groups of these orders have
cyclic Sylow subgroups and are solvable. Burnside's theorem handles the other
orders. Thus a perfect group of order below sixty is trivial.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

private theorem small_order_cases :
    ∀ n : Fin 60, 0 < n.val → Squarefree n.val ∨
      ∃ p q : Fin 14, p.val.Prime ∧ q.val.Prime ∧ n.val ∣ p.val ^ 5 * q.val ^ 5 := by
  decide +kernel

/-- Every finite group of order strictly below sixty is solvable. -/
theorem solvable_of_card_lt_sixty (G : Type*) [Group G] [Finite G]
    (lt : Nat.card G < 60) : Group.IsSolvable G := by
  rcases small_order_cases ⟨Nat.card G,lt⟩ Nat.card_pos with h | ⟨p,q,hp,hq,div⟩
  · let : IsZGroup G := IsZGroup.of_squarefree h
    infer_instance
  · exact FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers hp hq G div

/-- In rank below sixty the universal grading is trivial exactly when
forgetting a half-braiding distinguishes invertible isomorphism classes. -/
theorem forgetUnits_injective_iff_of_rank_lt_sixty (k : Type*) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type*) [Category* C] [FusionCategory k C]
    (lt : Nat.card (SimpleClass C) < 60) :
    Function.Injective (FusionCenter.forgetUnits C) ↔
      Subsingleton (semisimpleUniversalGradingGroup k C) := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  have surj := semisimpleUniversalGrading_faithful k (IsMultifusionCategory.semisimple (C := C) k)
  let := Finite.of_surjective _ surj
  let := solvable_of_card_lt_sixty _ ((Nat.card_le_card_of_surjective _ surj).trans_lt lt)
  exact forgetUnits_injective_iff_trivial_grading k C

/-- In rank below sixty, trivial invertibles in the center force the
universal grading group itself to be trivial. -/
theorem trivial_grading_of_rank_lt_sixty (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C]
    (lt : Nat.card (SimpleClass C) < 60)
    (inv : ∀ Z : Center C, IsTensorInvertible Z → Nonempty (Z ≅ 𝟙_ (Center C))) :
    Subsingleton (semisimpleUniversalGradingGroup k C) :=
  (forgetUnits_injective_iff_of_rank_lt_sixty k C lt).mp
    (forgetUnits_injective_of_trivial_center k C inv)

end CatLib
