/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:51:45 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HigherExpansion
public import CatLib.HopfAlgebra.Quantum.WeylConjugation

/-! # Cancellation in off-diagonal quantum reflections

After expanding in divided adjoints, the term of offset `n` includes
an alternating reflection sum. Changing the order of the divided powers
shows that only offset zero survives, and recovers the reflection operator.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Module Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable (X : WeightModule D) (i : ι)
local notation "q" => (D.param i)

/-- Reflection sum with the monomial shifted by the offset `n`. -/
def offset (s : Half) (d : ℤ) (n : ℕ) (x : X.obj.V) : X.obj.V :=
  ∑ t ∈ range (cap X i+1), (-weight q (n-1))^t • block X i s d t x

variable {X i} {x : X.obj.V} {a : ι → ℤ}

theorem offset_eq (hx : X.IntegralWeight a x) (s : Half) (d : ℤ) (n : ℕ)
    (hd : d = match s with | .pos => a i + n | .neg => a i - n) :
    offset X i s d n x = if n = 0 then operator X i x else 0 := by
  split
  · subst n
    have e : d = a i := by cases s <;> simp_all
    rw [operator_sum hx i s le_rfl, offset, e, Nat.cast_zero, zero_sub]
  let c := -weight q (n-1)
  let g (j u : ℕ) := (quantumChoose q n j * c^j) • c^u • block X i (flip s) d u x
  calc
    _ = ∑ t ∈ range (cap X i+n+1), c^t • block X i s d t x := by
      refine sum_subset (range_mono (by omega)) fun t _ ht => ?_
      rw [mem_range] at ht
      rw [block_vanish X i s d (by omega : cap X i < t), smul_zero]
    _ = ∑ t ∈ range (cap X i+n+1), ∑ j ∈ range (n+1),
        (if j ≤ t then g j (t-j) else 0) := by
      refine sum_congr rfl fun t _ => ?_
      rw [straighten hx s d n t hd, smul_sum]
      refine sum_congr rfl fun j _ => ?_
      split
      · unfold g
        rw [smul_smul, smul_smul, mul_assoc, ← pow_add, Nat.add_sub_cancel' ‹j ≤ t›, mul_comm]
      · rw [smul_zero]
    _ = ∑ j ∈ range (n+1), ∑ u ∈ range (cap X i+1), g j u := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => shift_sum _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj)) _ ?_
      intro u hu
      unfold g
      rw [block_vanish X i _ _ hu, smul_zero, smul_zero]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun u _ => ?_
      unfold g c
      rw [← sum_smul, choose_alternating q n (by omega), zero_smul]

/-- Stop the expansion at the Serre bound, allowing the order `t`
itself to be smaller or larger. -/
theorem adjoint_action (s : Half) (z : ℕ) (f : Specialized D)
    (h : ∀ r > z, higherAdjoint D s i z f r = 0) (t : ℕ) (x : X.obj.V) :
    X.obj.ρ (dp D s i t) (X.obj.ρ f x) =
      ∑ r ∈ range (z+1), if r ≤ t then weight q ((z : ℤ)-r) ^ (t-r) •
        X.obj.ρ (higherAdjoint D s i z f r) (X.obj.ρ (dp D s i (t-r)) x) else 0 := by
  rw [← Module.End.mul_apply, ← map_mul, higherAdjoint_expansion D s i z,
    map_sum, LinearMap.sum_apply, ← sum_filter]
  have e : (range (z+1)).filter (· ≤ t) = range (min t z + 1) := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  rw [e]
  symm
  refine Eq.trans (sum_congr rfl fun r _ => ?_)
    (sum_subset (range_mono (show min t z+1 ≤ t+1 by omega)) ?_)
  · rw [map_smul X.obj.ρ, LinearMap.smul_apply, map_mul, Module.End.mul_apply]
  · intro r hr hr'
    rw [mem_range] at hr hr'
    rw [h r (by omega), zero_mul, smul_zero, map_zero, LinearMap.zero_apply]

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
