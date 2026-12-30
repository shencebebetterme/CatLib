/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:34:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralCharacters
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Universal grading groups and trivial central invertibles

A character of the universal group twists the central lift of the unit.
If all invertibles in the center are trivial then this kills every character.
In characteristic zero the universal group is therefore perfect. In particular,
it must be trivial if solvable, for instance when its order divides a prime power.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
  (inv : ∀ Z : Center C, IsTensorInvertible Z → Nonempty (Z ≅ 𝟙_ (Center C)))
local notation "U" => semisimpleUniversalGradingGroup k C
open FusionCenter

/-- With a solvable universal group, uniqueness of invertible lifts
already forces the entire universal grading to be trivial. -/
theorem forgetUnits_injective_iff_trivial_grading [CharZero k] [Group.IsSolvable U] :
    Function.Injective (forgetUnits C) ↔ Subsingleton U := by
  rw [forgetUnits_injective_iff_perfect k C]
  constructor
  · intro h
    by_contra! n
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial U).ne h
  · intro sub
    exact top_unique fun g _ => by rw [sub.elim g 1]; exact Subgroup.one_mem _

include inv

omit [IsAlgClosed k] in
theorem forgetUnits_injective_of_trivial_center :
    Function.Injective (forgetUnits C) :=
  fun _ _ _ => (IsTensorInvertible.subsingleton_iff.mpr inv).elim _ _

/-- A character whose central lift is the unit must be trivial. -/
theorem grading_character_eq_one_of_center (χ : U →* kˣ) : χ = 1 :=
  ((forgetUnits_injective_iff_characters k C).mp
    (forgetUnits_injective_of_trivial_center k C inv)).elim _ _

variable [CharZero k]

/-- If the center has no nontrivial invertibles, the universal group is perfect. -/
theorem grading_commutator_eq_top_of_center : commutator U = ⊤ :=
  (forgetUnits_injective_iff_perfect k C).mp (forgetUnits_injective_of_trivial_center k C inv)

/-- A solvable universal group is trivial when the center has no nontrivial invertibles. -/
theorem trivial_grading_of_solvable_of_center [Group.IsSolvable U] : Subsingleton U :=
  (forgetUnits_injective_iff_trivial_grading k C).mp
    (forgetUnits_injective_of_trivial_center k C inv)

end

/-- A prime-power bound on the order suffices, without knowing the order exactly. -/
theorem trivial_grading_of_center (C : Type*) [Category* C] [FusionCategory ℂ C]
    (p : ℕ) (hp : Nat.Prime p) (n : ℕ)
    (div : Nat.card (semisimpleUniversalGradingGroup ℂ C) ∣ p ^ n)
    (inv : ∀ Z : Center C, IsTensorInvertible Z → Nonempty (Z ≅ 𝟙_ (Center C))) :
    Subsingleton (semisimpleUniversalGradingGroup ℂ C) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Finite (semisimpleUniversalGradingGroup ℂ C) :=
    Nat.finite_of_card_ne_zero (fun h => (pow_ne_zero n hp.ne_zero)
      (Nat.eq_zero_of_zero_dvd (h ▸ div)))
  let := (IsPGroup.of_card_dvd_pow div).isNilpotent
  exact trivial_grading_of_solvable_of_center ℂ C inv

end CatLib
