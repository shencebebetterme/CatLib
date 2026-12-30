/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:35:55 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnitLiftExact
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import CatLib.GroupTheory.CharacterOrder

/-! # Universal grading characters and invertible central lifts

In characteristic zero, invertible half-braidings are unique up to
isomorphism when they exist if and only if the universal grading
group is perfect. Triviality of the universal grading is unnecessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
local notation "U" => semisimpleUniversalGradingGroup k C

/-- The universal grading characters are precisely the central unit lifts. -/
def characterKernel : (forgetUnits C).ker ≃* (U →* kˣ) :=
  (unitLiftsEquiv k).symm.trans
    (TensorIdentityAut.characterEquiv k (IsMultifusionCategory.semisimple k))

/-- A chosen central invertible object makes the other lifts of its
underlying class into a copy of the character group. -/
def characterFiber (u : (Skeleton (Center C))ˣ) :
    (U →* kˣ) ≃ {v // forgetUnits C v = forgetUnits C u} :=
  (TensorIdentityAut.characterEquiv k (IsMultifusionCategory.semisimple (C := C) k)).symm.toEquiv.trans
    (liftFiberEquiv k u)

theorem forgetUnits_injective_iff_characters :
    Function.Injective (forgetUnits C) ↔ Subsingleton (U →* kˣ) := by
  rw [forgetUnits_injective_iff k]
  exact (TensorIdentityAut.characterEquiv k
    (IsMultifusionCategory.semisimple (C := C) k)).subsingleton_congr

private theorem finite_universal : Finite U := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  exact Finite.of_surjective _
    (semisimpleUniversalGrading_faithful k (IsMultifusionCategory.semisimple k))

/-- The kernel has order invertible in the field, whether or not
the center is semisimple. -/
theorem card_forgetUnits_ker_ne_zero :
    (Nat.card (forgetUnits C).ker : k) ≠ 0 := by
  let := finite_universal k C
  rw [Nat.card_congr (characterKernel k C).toEquiv]
  exact card_characters_ne_zero k _

theorem card_forgetUnits_ker_eq_ordCompl (p : ℕ) [CharP k p] :
    Nat.card (forgetUnits C).ker = ordCompl[p] (Nat.card (Abelianization U)) := by
  let := finite_universal k C
  rw [Nat.card_congr (characterKernel k C).toEquiv, card_characters_eq_ordCompl k _ p]

/-- In positive characteristic, a nontrivial abelianization can be
invisible to all central unit lifts precisely when it is a p-group. -/
theorem forgetUnits_injective_iff_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p] :
    Function.Injective (forgetUnits C) ↔ IsPGroup p (Abelianization U) := by
  let := finite_universal k C
  rw [forgetUnits_injective_iff_characters k, subsingleton_characters_iff_abelianization_isPGroup]

variable [CharZero k]

theorem forgetUnits_injective_iff_perfect :
    Function.Injective (forgetUnits C) ↔ commutator U = ⊤ := by
  let := finite_universal k C
  rw [forgetUnits_injective_iff_characters k,subsingleton_characters_iff]

theorem card_forgetUnits_ker :
    Nat.card (forgetUnits C).ker = Nat.card (Abelianization U) := by
  rw [card_forgetUnits_ker_eq_ordCompl k C 0, Nat.ordCompl_of_not_prime _ _ (by decide)]

theorem card_central_units :
    Nat.card (Skeleton (Center C))ˣ =
      Nat.card (Abelianization U) * Nat.card (forgetUnits C).range := by
  rw [← card_forgetUnits_ker k C,Subgroup.card_ker_mul_card_range]

end CatLib.FusionCenter
