/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:52:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylOffDiagonalSum

/-! # Quantum reflection of a bounded divided adjoint

Suppose an element changes the simple coordinate by `±z`, commutes with
the divided powers of one sign and satisfies the higher Serre relations
for the other sign. Conjugating its action by the Weyl operator gives
its top divided adjoint, with the signed power dictated by the normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Module Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable {X : WeightModule D} {x : X.obj.V} {a b : ι → ℤ}
variable (i : ι) (z : ℕ) (f : Specialized D)
local notation "q" => (D.param i)
local notation "c" => (-weight (D.param i) (-1))

private theorem ratio (u : ℕ) :
    c * weight q u = -weight q (u-1) := by
  rw [neg_mul, ← weight_add, show (-1 : ℤ)+u = u-1 by omega]

section Positive

variable (hc : ∀ n, dp D .neg i n * f = f * dp D .neg i n)
  (hs : ∀ r > z, higherAdjoint D .pos i z f r = 0)
include hc hs

private theorem expand_pos (m : ℤ) (t : ℕ) (x : X.obj.V) :
    c^t • block X i .neg (m-z) t (X.obj.ρ f x) =
      ∑ r ∈ range (z+1), if r ≤ t then
        c^r • X.obj.ρ (higherAdjoint D .pos i z f r)
          ((-weight q (((z-r : ℕ) : ℤ)-1))^(t-r) •
            block X i .neg (m-((z-r : ℕ) : ℤ)) (t-r) x) else 0 := by
  rw [block.eq_def]
  split
  · dsimp only
    rw [← Module.End.mul_apply (X.obj.ρ (dp D .neg i _)), ← map_mul, hc, map_mul,
      Module.End.mul_apply, adjoint_action .pos z f hs, smul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    split
    · have e : m-((z-r : ℕ) : ℤ)+((t-r : ℕ) : ℤ) = m-z+t := by omega
      rw [block.eq_def, e, ite_eq_left ‹0 ≤ m-z+t›, map_smul, ← ratio, mul_pow,
        smul_smul, smul_smul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' ‹r ≤ t›,
        Nat.cast_sub (by omega : r ≤ z)]
    · rw [smul_zero]
  · rw [smul_zero]
    symm
    refine sum_eq_zero fun r hr => ?_
    rw [mem_range] at hr
    split
    · rw [block.eq_def, ite_eq_right (by omega), smul_zero, map_zero, smul_zero]
    · rfl

/-- The action of a bounded positive adjoint after reflection. -/
theorem adjoint_pos (hx : X.IntegralWeight a x) (hy : X.IntegralWeight b (X.obj.ρ f x))
    (hb : b i = a i - z) :
    operator X i (X.obj.ρ f x) =
      c^z • X.obj.ρ (higherAdjoint D .pos i z f z) (operator X i x) := by
  rw [operator_sum hy i .neg (Nat.le_add_right _ z), hb]
  simp_rw [expand_pos i z f hc hs]
  rw [sum_comm]
  let g (r u : ℕ) := c^r • X.obj.ρ (higherAdjoint D .pos i z f r)
    ((-weight q (((z-r : ℕ) : ℤ)-1))^u • block X i .neg (a i-((z-r : ℕ) : ℤ)) u x)
  calc
    _ = ∑ r ∈ range (z+1), ∑ u ∈ range (cap X i+1), g r u := by
      refine sum_congr rfl fun r hr =>
        shift_sum (cap X i) z r (Nat.le_of_lt_succ (mem_range.mp hr)) (g r) ?_
      intro u hu
      unfold g
      rw [block_vanish X i _ _ hu, smul_zero, map_zero, smul_zero]
    _ = ∑ r ∈ range (z+1), c^r • X.obj.ρ (higherAdjoint D .pos i z f r)
        (if z-r = 0 then operator X i x else 0) := by
      refine sum_congr rfl fun r _ => ?_
      rw [← offset_eq (i := i) hx .neg _ (z-r) rfl, offset, map_sum, smul_sum]
    _ = _ := by
      rw [sum_eq_single_of_mem z (mem_range.mpr (Nat.lt_succ_self _)), Nat.sub_self,
        ite_eq_left rfl]
      intro r hr hr'
      rw [mem_range] at hr
      rw [ite_eq_right (by omega), map_zero, smul_zero]

end Positive

section Negative

variable (hc : ∀ n, dp D .pos i n * f = f * dp D .pos i n)
  (hs : ∀ r > z, higherAdjoint D .neg i z f r = 0)
include hc hs

private theorem expand_neg (m : ℤ) (t : ℕ) (x : X.obj.V) :
    c^t • block X i .pos (m+z) t (X.obj.ρ f x) =
      ∑ r ∈ range (z+1), weight q (((z-r : ℕ) : ℤ)*(m+((z-r : ℕ) : ℤ))) •
        X.obj.ρ (higherAdjoint D .neg i z f r)
          ((-weight q (((z-r : ℕ) : ℤ)-1))^t • block X i .pos (m+((z-r : ℕ) : ℤ)) t x) := by
  rw [block.eq_def]
  split
  · dsimp only
    rw [← Module.End.mul_apply (X.obj.ρ (dp D .pos i t)), ← map_mul, hc, map_mul,
      Module.End.mul_apply, adjoint_action .neg z f hs, smul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    split
    · have e : (m+z+t).toNat-r = (m+((z-r : ℕ) : ℤ)+t).toNat := by omega
      rw [block.eq_def, ite_eq_left (by omega), ← e, map_smul, ← ratio, mul_pow,
        smul_smul, smul_smul, mul_left_comm (weight q (_ * _)), Nat.cast_sub (by omega : r ≤ z)]
      congr 2
      rw [weight_eq, weight_eq, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ (Units.ne_zero _)]
      congr 1
      rw [show (((m+z+t).toNat-r : ℕ) : ℤ) = m+z+t-r by omega]
      ring
    · rw [smul_zero, block.eq_def, ite_eq_right (by omega), smul_zero, map_zero, smul_zero]
  · rw [smul_zero]
    symm
    refine sum_eq_zero fun r hr => ?_
    rw [mem_range] at hr
    rw [block.eq_def, ite_eq_right (by omega), smul_zero, map_zero, smul_zero]

/-- The action of a bounded negative adjoint after reflection. -/
theorem adjoint_neg (hx : X.IntegralWeight a x) (hy : X.IntegralWeight b (X.obj.ρ f x))
    (hb : b i = a i + z) :
    operator X i (X.obj.ρ f x) =
      X.obj.ρ (higherAdjoint D .neg i z f z) (operator X i x) := by
  rw [operator_sum hy i .pos le_rfl, hb]
  simp_rw [expand_neg i z f hc hs]
  rw [sum_comm, sum_eq_single_of_mem z (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [← smul_sum, ← map_sum, ← offset, offset_eq hx .pos _ (z-z) rfl,
      Nat.sub_self, Nat.cast_zero, zero_mul, weight_zero, one_smul, ite_eq_left rfl]
  · intro r hr hr'
    rw [mem_range] at hr
    rw [← smul_sum, ← map_sum, ← offset, offset_eq hx .pos _ (z-r) rfl,
      ite_eq_right (by omega), map_zero, smul_zero]

end Negative
end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
