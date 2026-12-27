/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:23:03 +08:00
-/
import CatLib.ModularFunctor.LevelThreeLinking

/-! # Level-three surgery on one-component and singular presentations -/

open CatLib.ModularFunctor.CyclicSurgery Matrix

-- Framing 2 has a two-torsion class with nonzero self-pairing.
example : normalizedScalar (N := 2) levelThreeRoot
    (diagonal fun _ : Fin 1 => (2 : ℤ)) = 0 := by
  rw [levelThree_eq_zero_iff (isSymm_diagonal _)]
  exact ⟨1, fun _ => by simp [mulVec_diagonal], by norm_num [dotProduct, mulVec_diagonal]⟩

-- Framing 4 has even order as well, but all two-torsion self-pairings vanish.
example : normalizedScalar (N := 2) levelThreeRoot
    (diagonal fun _ : Fin 1 => (4 : ℤ)) ≠ 0 := by
  rw [Ne, levelThree_eq_zero_iff (isSymm_diagonal _)]
  rintro ⟨y, _, h⟩
  apply h
  simp [dotProduct, mulVec_diagonal]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

-- The radical of a zero matrix contributes one square root per generator.
example (n : ℕ) : normalizedScalar (N := 2) levelThreeRoot
    (0 : Matrix (Fin n) (Fin n) ℤ) = (Real.sqrt 2 : ℂ) ^ n := by
  have h : (0 : Matrix (Fin n) (Fin n) ℤ).Presents (AddMonoidHom.id _) :=
    ⟨Function.surjective_id, fun x => by simp [eq_comm]⟩
  rw [levelThree_of_torsionFree isSymm_zero h, Module.finrank_fin_fun]

#print axioms Matrix.Presents.zmodHomEquiv
#print axioms CatLib.IntegralForm.sum_discriminantWeight
#print axioms CatLib.IntegralForm.sum_parityWeight
#print axioms levelThree_eq
#print axioms levelThree_eq_zero_iff_self
#print axioms levelThree_nonzero
#print axioms levelThree_eq_linking
#print axioms levelThree_eq_exp_sum
