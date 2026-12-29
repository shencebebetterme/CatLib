/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:43:55 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerRelations
public import Mathlib.GroupTheory.OrderOfElement
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning

/-! # Generation of Lusztig's specialization at a parameter of infinite order

Each local parameter still has infinite order, so the torus separates integral
weights and all quantum factorials are invertible. Thus the ordinary Chevalley
generators generate the whole divided-power algebra after specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

variable {k ι : Type*} [Field k] (D : Datum k ι)

theorem Datum.generic_weight_injective (hq : ¬ IsOfFinOrder D.q) (i : ι) :
    Function.Injective (weight (D.param i)) := by
  have hi : ¬ IsOfFinOrder (D.param i) := fun h => hq (h.of_pow (D.pos i).ne')
  exact fun _ _ e => injective_zpow_iff_not_isOfFinOrder.mpr hi (Units.ext e)

theorem Datum.generic_factorial_ne_zero (hq : ¬ IsOfFinOrder D.q) (i : ι) (n : ℕ) :
    quantumFactorial (D.param i) n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quantumFactorial_succ, quantumInteger, ← weight_eq, ← weight_eq]
    apply mul_ne_zero ih
    apply div_ne_zero _ (sub_ne_zero.mpr (D.admissible i))
    exact sub_ne_zero.mpr fun e => by
      have := D.generic_weight_injective hq i e
      omega

namespace Lusztig

/-- The ordinary presentation maps onto Lusztig's specialization at generic `q`. -/
theorem fromOrdinary_surjective (hq : ¬ IsOfFinOrder D.q) :
    Function.Surjective (fromOrdinary D) := by
  let R := (fromOrdinary D).range
  have hg (g : Generator ι) : generator D g ∈ R := ⟨gen D g, fromOrdinary_gen D g⟩
  intro x
  change x ∈ R
  induction x using generator_induction D with
  | one => exact R.one_mem
  | smul r _ hy => exact R.smul_mem hy r
  | add _ _ hy hz => exact R.add_mem hy hz
  | tor i _ hy => exact R.mul_mem (hg (.K i)) hy
  | inv i _ hy => exact R.mul_mem (hg (.Kinv i)) hy
  | gen s i n _ hy =>
    refine R.mul_mem ?_ hy
    apply (R.toSubmodule.smul_mem_iff (D.generic_factorial_ne_zero hq i n)).mp
    rw [← ordinary_pow]
    apply R.pow_mem
    cases s
    · exact hg (.E i)
    · exact hg (.F i)

end Lusztig
end CatLib.QuantumGroup
