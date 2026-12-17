/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Unit, associativity and duality laws for fusion multiplicities -/

@[expose] public section
namespace CatLib

/-- The structure constants on a numbered basis. The first two labels are multiplied,
and the last label indexes the output coefficient. -/
abbrev FusionTable (n : ℕ) := Fin n → Fin n → Fin n → ℕ

namespace FusionTable

variable {n : ℕ}

/-- The coefficient identities for a unital based ring with duality. -/
def Laws (t : FusionTable n) (u : Fin n) (dual : Fin n → Fin n) : Prop :=
  (∀ i k, t u i k = if i = k then 1 else 0) ∧
  (∀ i k, t i u k = if i = k then 1 else 0) ∧
  (∀ i, dual (dual i) = i) ∧
  (∀ i j, t i j u = if dual i = j then 1 else 0) ∧
  (∀ i j k, t i j k = t (dual j) (dual i) (dual k)) ∧
  (∀ i j k l, ∑ a, t i j a * t a k l = ∑ a, t j k a * t i a l)

instance (t : FusionTable n) (u : Fin n) (dual : Fin n → Fin n) :
    Decidable (t.Laws u dual) := by unfold Laws; infer_instance

namespace Laws

variable {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n} (h : t.Laws u d)
include h

/-- Multiplication on the left by the unit fixes each basis vector. -/
theorem leftUnit (i k : Fin n) : t u i k = if i = k then 1 else 0 := h.1 i k

/-- Multiplication on the right by the unit fixes each basis vector. -/
theorem rightUnit (i k : Fin n) : t i u k = if i = k then 1 else 0 := h.2.1 i k

/-- Dualizing twice fixes every label. -/
theorem dual_involutive (i : Fin n) : d (d i) = i := h.2.2.1 i

/-- The unit occurs once in the product of a label with its dual and vanishes otherwise. -/
theorem coeff_unit (i j : Fin n) : t i j u = if d i = j then 1 else 0 := h.2.2.2.1 i j

/-- Duality reverses the order of the factors in each structure constant. -/
theorem dual_mul (i j k : Fin n) : t i j k = t (d j) (d i) (d k) := h.2.2.2.2.1 i j k

/-- The two bracketings of the triple product `i * j * k` have the same coefficient at `l`. -/
theorem assoc (i j k l : Fin n) : ∑ a, t i j a * t a k l = ∑ a, t j k a * t i a l :=
  h.2.2.2.2.2 i j k l

end Laws

/-- The coefficient of the dual of `k` in `i * j` is cyclic in the three labels. -/
theorem Laws.coeff_cyclic {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n}
    (h : t.Laws u d) (i j k : Fin n) : t i j (d k) = t j k (d i) := by
  obtain ⟨_, _, di, pairing, _, a⟩ := h
  have swap (s : Fin n) : d s = k ↔ s = d k := by
    constructor
    · intro e
      rw [← e, di]
    · rintro rfl
      exact di k
  simpa [pairing, swap] using a i j k u

end FusionTable
end CatLib
