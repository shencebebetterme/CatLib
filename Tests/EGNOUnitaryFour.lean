/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:28:42 +08:00
-/
import CatLib.GroupTheory.UnitaryFourOrder

open Matrix Subgroup CatLib.Unitary

variable {F : Type*} [Field F] [Finite F] [StarRing F]
    (card : Nat.card F = 4) (star_pow : ∀ t : F, star t = t^2)
include card star_pow

example : 5 ∣ Nat.card (specialUnitaryGroup (Fin 4) F ⧸ center (specialUnitaryGroup (Fin 4) F)) ∧
    ¬ 5^2 ∣ Nat.card (specialUnitaryGroup (Fin 4) F ⧸ center (specialUnitaryGroup (Fin 4) F)) := by
  rw [card_psu_four_two card star_pow]
  decide

example : 11 ∣ Nat.card (specialUnitaryGroup (Fin 5) F ⧸ center (specialUnitaryGroup (Fin 5) F)) ∧
    ¬ 11^2 ∣ Nat.card (specialUnitaryGroup (Fin 5) F ⧸ center (specialUnitaryGroup (Fin 5) F)) := by
  rw [card_psu_five_two card star_pow]
  decide

#print axioms norm_one_of_card_four
#print axioms card_normFiber_succ
#print axioms card_normFiber_four
#print axioms hermitianProduct_add
#print axioms hermitianProduct_smul
#print axioms hermitianProduct_symm
#print axioms hermitianProduct_nondegenerate
#print axioms unitaryFrameEquiv
#print axioms card_unitary_succ
#print axioms card_unitary_four
#print axioms card_special_four
#print axioms card_psu_four
#print axioms card_psu_four_two
#print axioms card_psu_five_two
