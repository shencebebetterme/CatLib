/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:24:55 +08:00
-/
import CatLib.ModularFunctor.SpinIsometry

/-! # Congruence and stabilization of individual sectors -/

open CatLib Matrix ModularFunctor.GradedSurgery
open scoped Classical

private def slide : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
private def undo : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]

private theorem slide_unit : slide * undo = 1 ∧ undo * slide = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [slide, undo, mul_apply, Fin.sum_univ_two, Matrix.one_apply]

-- A slide replaces the first old degree by the product of the two new ones.
example {k L G : Type*} [Field k] [CommGroup L] [Fintype L] [CommGroup G]
    (q : PreMetricForm k L) (d : L →* G) {A : Matrix (Fin 2) (Fin 2) ℤ} (ha : A.IsSymm)
    (y : Fin 2 → G) :
    q.colourSector d (slideᵀ * A * slide) y = q.colourSector d A ![y 0 * y 1, y 1] := by
  rw [q.colourSector_congruence d ha slide_unit.1 slide_unit.2]
  congr 1
  funext i
  fin_cases i <;> simp [slide, powerMap_apply, Fin.prod_univ_two]

-- A mixed-sign stabilization still has exactly one allowed extension.
example {G : Type*} [CommGroup G] (c : G) (y : Fin 2 → G) :
    IsCharacteristic (diagonal ![(1 : ℤ), -1]) c y ↔ y = fun _ => c :=
  characteristic_diagonal_iff (by intro i; fin_cases i <;> simp) _

#print axioms Matrix.powerPair_congr
#print axioms AbelianThreeCocycle.RepresentsQuadratic.push
#print axioms Matrix.PresentsLinkingPairing.stable_congruence
#print axioms characteristic_congruence_iff
#print axioms PreMetricForm.colourSector_congruence
#print axioms surgerySector_congruence
#print axioms surgerySector_stabilization
#print axioms match_of_stable_congruence
#print axioms match_of_pointed_isometry
#print axioms match_spin_of_isometry
