/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:23:52 +08:00
-/
import CatLib.Modular.WZW.TypeCTriangular

/-! # The regular restriction detects the formal alcove identity -/

open CatLib CatLib.WZW CatLib.WZW.TypeC
noncomputable section
variable {t : DynkinType} {k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)

example (a : Weight t k) : a.HasAlcoveCharacter ↔ ∀ b, a.actualCharacter b = t.character k a.val b :=
  ⟨fun h b => a.actualCharacter_eq b h, a.hasAlcoveCharacter_of_actualCharacter⟩

example (r : ℕ) (hr : r ≤ n) :
    ∃ c : Fin (r-1) → ℂ, ∀ b : Weight (.C n hn) k,
      (exterior hn hk r).actualCharacter b =
        (DynkinType.C n hn).character k (exterior hn hk r).val b +
          ∑ i, c i * (DynkinType.C n hn).character k (exterior hn hk i.val).val b :=
  exterior_triangular hn hk r hr

#print axioms Weight.hasAlcoveCharacter_of_actualCharacter
#print axioms Weight.characterCoefficient_grading
#print axioms exterior_triangular
