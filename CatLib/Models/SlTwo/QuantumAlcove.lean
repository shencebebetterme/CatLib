/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:56:10 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.WeylPair
public import CatLib.HopfAlgebra.Quantum.SL2.WeylSchur
public import CatLib.Models.SlTwo.SMatrix
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The Weyl alcove and its first negligible object

For q² of order ℓ+2 the strings of highest weights 0 through ℓ give
orthogonal Schur objects. The next string still has invertible divided
power denominators but its quantum dimension is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open Matrix QuantumSL2Generator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {q : kˣ} {ℓ : ℕ}

/-- The labelling of the Weyl matrices by the original sl₂ weights. -/
def alcove (q : kˣ) (ℓ : ℕ) : Family k where
  Label := SlTwo.Weight ℓ
  J a := Fin (a.val+1)
  finite _ := inferInstance
  decEq _ := inferInstance
  act a := moduleData q a.val

theorem resolved (a : ℕ) (ha : a ≤ ℓ) : Resolution (alcove q ℓ) (moduleData q a) 1 :=
  Resolution.single (alcove q ℓ) ⟨a,by omega⟩

variable (h : IsPrimitiveRoot ((q : k)^2) (ℓ+2))
include h

theorem not_self_inverse : (q : k) ≠ (q : k)⁻¹ := by
  intro e
  apply h.pow_ne_one_of_pos_of_lt (show 1 ≠ 0 by decide) (by omega)
  rw [pow_one,sq,← mul_inv_cancel₀ q.ne_zero]
  exact congrArg ((q : k) * ·) e

theorem qint_zero_iff (n : ℕ) :
    quantumInteger k q n = 0 ↔ ℓ+2 ∣ n := by
  rw [quantumInteger_eq_zero_iff q (not_self_inverse h), h.eq_orderOf.symm]

theorem qint_ne_zero {m : ℕ} (hm : m ≤ ℓ+1) (j : ℕ) (hj : 0 < j) (hjm : j ≤ m) :
    quantumInteger k q j ≠ 0 :=
  fun e => (show j < ℓ+2 by omega).not_ge (Nat.le_of_dvd hj ((qint_zero_iff h j).mp e))

theorem schur : (alcove q ℓ).IsSchur where
  schur a := scalar q (qint_ne_zero h (le_of_lt a.isLt))
  disjoint a b ne := disjoint q (qint_ne_zero h (le_of_lt a.isLt))
    (qint_ne_zero h (le_of_lt b.isLt)) (fun e => ne (Fin.ext e))
  dimension a := by
    change trace (act q a.val K) ≠ 0
    rw [quantum_dimension q (not_self_inverse h)]
    have e := qint_ne_zero h (m := ℓ+1) le_rfl (a.val+1) (by omega) a.isLt
    simpa using e

theorem wall : TraceZero (act q (ℓ+1)) 1 := by
  apply trace_zero q (qint_ne_zero h le_rfl) (not_self_inverse h)
  simpa [add_assoc] using (qint_zero_iff h (ℓ+2)).mpr (dvd_refl _)

theorem resolved_or_wall (a : ℕ) (ha : a ≤ ℓ+1) :
    Resolution (alcove q ℓ) (moduleData q a) 1 := by
  rcases eq_or_lt_of_le ha with rfl | lt
  · exact .discard (wall h)
  · exact resolved a (by omega)

/-- Resolve a fundamental product at any nonzero input weight,
discarding the higher summand exactly at the boundary. -/
theorem resolve_succ (n : ℕ) (hn : n+1 ≤ ℓ) :
    Resolution (alcove q ℓ)
      (DividedOperators.tensor q (moduleData q (n+1)) (std q)) 1 := by
  have b := not_self_inverse h
  have l := qint_ne_zero h (m := n+2) (by omega)
  rw [← total q n (denominator q n l)]
  have e := (resolved_or_wall h (n+2) (by omega)).through
    (up_divided q n b l) (upProj_divided q n b l)
  have f := (resolved (q := q) (ℓ := ℓ) n (by omega)).through
    (down_divided q n b l) (downProj_divided q n b l)
  rw [Matrix.mul_one] at e f
  exact .add e f

end CatLib.QuantumSL2.Weyl
