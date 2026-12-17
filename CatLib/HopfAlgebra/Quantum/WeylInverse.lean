/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:09:10 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylOffDiagonal

/-! # Inverse conjugation of off-diagonal divided powers

Moving the divided adjoints to the right gives the inverse conjugation
formulas. Each reversed adjoint changes the weight, and all shifts except
the final one cancel by the offset sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open Module Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable {X : WeightModule D} {a : ι → ℤ} {x : X.obj.V}

theorem IntegralWeight.sum {α : Type} (t : Finset α) (v : α → X.obj.V)
    (hv : ∀ j ∈ t, X.IntegralWeight a (v j)) : X.IntegralWeight a (∑ j ∈ t, v j) :=
  ⟨by rw [map_sum]; exact sum_congr rfl fun j hj => (hv j hj).proj,
    fun i n => by rw [map_sum]; exact sum_eq_zero fun j hj => (hv j hj).normalized i n⟩

theorem IntegralWeight.reverse (hx : X.IntegralWeight a x) (s : Half) (i j : ι) (n z r : ℕ) :
    X.IntegralWeight (a + displacement D s j n + displacement D s i r)
      (X.obj.ρ (reverseAdjoint D s i z (dp D s j n) r) x) := by
  rw [reverseAdjoint, map_sum, LinearMap.sum_apply]
  refine IntegralWeight.sum _ _ fun b hb => ?_
  rw [mem_range] at hb
  rw [map_smul X.obj.ρ, LinearMap.smul_apply, map_mul, Module.End.mul_apply, map_mul,
    Module.End.mul_apply]
  have e : a + displacement D s j n + displacement D s i r =
      a + displacement D s i (r-b) + displacement D s j n + displacement D s i b := by
    funext l
    simp only [Pi.add_apply, displacement, Nat.cast_sub (show b ≤ r by omega)]
    ring
  rw [e]
  exact (((hx.shift s i (r-b)).shift s j n).shift s i b).smul _

namespace Weyl
variable (i : ι) {j : ι} (hij : i ≠ j) (n : ℕ)
local notation "q" => (D.param i)
local notation "c" => (-weight (D.param i) (-1))
local notation "z" => (n * D.mult i j)
local notation "v" => (fun s r => X.obj.ρ (reverseAdjoint D s i z (dp D s j n) r) x)

include hij

private theorem inverse_expand (s : Half) (u : ℕ) (x : X.obj.V) :
    X.obj.ρ (dp D s j n) (X.obj.ρ (dp D s i u) x) =
      ∑ r ∈ range (z+1), if r ≤ u then weight q ((z : ℤ)-r) ^ (u-r) •
        X.obj.ρ (dp D s i (u-r)) (X.obj.ρ (reverseAdjoint D s i z (dp D s j n) r) x)
        else 0 := by
  rw [← Module.End.mul_apply, ← map_mul, reverseAdjoint_expansion D s i z,
    map_sum, LinearMap.sum_apply, ← sum_filter]
  have e : (range (z+1)).filter (· ≤ u) = range (min u z + 1) := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  rw [e]
  symm
  refine Eq.trans (sum_congr rfl fun r _ => ?_)
    (sum_subset (range_mono (show min u z+1 ≤ u+1 by omega)) ?_)
  · rw [map_smul X.obj.ρ, LinearMap.smul_apply, map_mul, Module.End.mul_apply, Nat.cast_mul]
  · intro r hr hr'
    rw [mem_range] at hr hr'
    rw [reverseAdjoint_vanish D s i _ _ (higherSerre D s hij n) r (by omega),
      mul_zero, smul_zero, map_zero, LinearMap.zero_apply]

private theorem inverse_offset (hx : X.IntegralWeight a x) (s : Half)
    {r : ℕ} (hr : r ≤ z) :
    offset X i s (match s with | .pos => a i+r | .neg => a i-r) (z-r) (v s r) =
      if z-r = 0 then operator X i (v s r) else 0 := by
  refine offset_eq (hx.reverse s i j n z r) s _ _ ?_
  cases s <;> simp only [Pi.add_apply, displacement, D.diag, ← D.neg_mult hij,
    Nat.cast_sub hr, Nat.cast_mul] <;> ring

private theorem inverse_pos_term (m : ℤ) (t : ℕ) :
    X.obj.ρ (dp D .pos j n) (c^t • block X i .pos m t x) =
      ∑ r ∈ range (z+1), if r ≤ t then c^r •
        (-weight q (((z-r : ℕ) : ℤ)-1))^(t-r) •
          block X i .pos (m+r) (t-r) (v .pos r) else 0 := by
  rw [block.eq_def]
  split
  · dsimp only
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, dp_cross D (Ne.symm hij) n,
      map_mul, Module.End.mul_apply, inverse_expand i hij n .pos, map_sum, smul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    split
    · rw [block.eq_def, show m+r+((t-r : ℕ) : ℤ) = m+t by omega, ite_eq_left ‹0 ≤ m+t›,
        map_smul, show -weight q (((z-r : ℕ) : ℤ)-1) = c * weight q ((z : ℤ)-r) by
          rw [neg_mul, ← weight_add, Nat.cast_sub (by omega : r ≤ z),
            show (-1 : ℤ)+(z-r) = z-r-1 by omega, Nat.cast_mul],
        mul_pow, smul_smul, smul_smul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' ‹r ≤ t›]
    · rw [map_zero, smul_zero]
  · rw [smul_zero, map_zero]
    symm
    refine sum_eq_zero fun r _ => ?_
    split
    · rw [block.eq_def, ite_eq_right (by omega), smul_zero, smul_zero]
    · rfl

theorem inverse_pos (hx : X.IntegralWeight a x) :
    X.obj.ρ (dp D .pos j n) (operator X i x) =
      c^z • operator X i (v .pos z) := by
  rw [operator_sum hx i .pos (Nat.le_add_right _ z), map_sum]
  simp_rw [inverse_pos_term i hij n]
  rw [sum_comm]
  let g (r u : ℕ) := c^r • (-weight q (((z-r : ℕ) : ℤ)-1))^u •
    block X i .pos (a i+r) u (v .pos r)
  calc
    _ = ∑ r ∈ range (z+1), ∑ u ∈ range (cap X i+1), g r u := by
      refine sum_congr rfl fun r hr =>
        shift_sum (cap X i) z r (Nat.le_of_lt_succ (mem_range.mp hr)) (g r) ?_
      intro u hu
      unfold g
      rw [block_vanish X i _ _ hu, smul_zero, smul_zero]
    _ = ∑ r ∈ range (z+1), c^r • (if z-r = 0 then operator X i (v .pos r) else 0) := by
      refine sum_congr rfl fun r hr => ?_
      rw [← inverse_offset i hij n hx .pos (Nat.le_of_lt_succ (mem_range.mp hr)),
        offset, smul_sum]
    _ = _ := by
      rw [sum_eq_single_of_mem z (mem_range.mpr (Nat.lt_succ_self _)), Nat.sub_self,
        ite_eq_left rfl]
      intro r hr hr'
      rw [mem_range] at hr
      rw [ite_eq_right (by omega), smul_zero]

private theorem inverse_neg_term (m : ℤ) (t : ℕ) :
    X.obj.ρ (dp D .neg j n) (c^t • block X i .neg m t x) =
      ∑ r ∈ range (z+1), weight q (((z-r : ℕ) : ℤ)*(m-r)) •
        (-weight q (((z-r : ℕ) : ℤ)-1))^t • block X i .neg (m-r) t (v .neg r) := by
  rw [block.eq_def]
  split
  · dsimp only
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, ← dp_cross D hij t n,
      map_mul, Module.End.mul_apply, inverse_expand i hij n .neg, map_sum, smul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    split
    · have e : (m+t).toNat-r = (m-r+t).toNat := by omega
      rw [block.eq_def, ite_eq_left (by omega), ← e, map_smul,
        show -weight q (((z-r : ℕ) : ℤ)-1) = c * weight q ((z : ℤ)-r) by
          rw [neg_mul, ← weight_add, Nat.cast_sub (by omega : r ≤ z),
            show (-1 : ℤ)+(z-r) = z-r-1 by omega, Nat.cast_mul],
        mul_pow, smul_smul, smul_smul, mul_left_comm (weight q (_ * _)),
        Nat.cast_sub (by omega : r ≤ z), Nat.cast_mul]
      congr 2
      rw [weight_eq, weight_eq, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ (Units.ne_zero _)]
      congr 1
      rw [show (((m+t).toNat-r : ℕ) : ℤ) = m+t-r by omega]
      ring
    · rw [map_zero, smul_zero, block.eq_def, ite_eq_right (by omega), smul_zero, smul_zero]
  · rw [smul_zero, map_zero]
    symm
    refine sum_eq_zero fun r _ => ?_
    rw [block.eq_def, ite_eq_right (by omega), smul_zero, smul_zero]

theorem inverse_neg (hx : X.IntegralWeight a x) :
    X.obj.ρ (dp D .neg j n) (operator X i x) = operator X i (v .neg z) := by
  rw [operator_sum hx i .neg le_rfl, map_sum]
  simp_rw [inverse_neg_term i hij n]
  rw [sum_comm, sum_eq_single_of_mem z (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [← smul_sum, ← offset, inverse_offset i hij n hx .neg le_rfl,
      Nat.sub_self, Nat.cast_zero, zero_mul, weight_zero, one_smul, ite_eq_left rfl]
  · intro r hr hr'
    rw [mem_range] at hr
    rw [← smul_sum, ← offset, inverse_offset i hij n hx .neg (by omega : r ≤ z),
      ite_eq_right (by omega), smul_zero]

/-- Image of an off-diagonal divided power by inverse conjugation. -/
theorem conj_reverse (hX : X.HasIntegralWeights) (s : Half) :
    (equiv X i hX).conj (X.obj.ρ (reverseAdjoint D s i z (dp D s j n) z)) =
      match s with
      | .pos => (c^z)⁻¹ • X.obj.ρ (dp D .pos j n)
      | .neg => X.obj.ρ (dp D .neg j n) := by
  apply conj_eq
  intro a x hx
  cases s
  · dsimp only
    rw [LinearMap.smul_apply, inverse_pos i hij n hx, inv_smul_smul₀
      (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _)))]
  · exact (inverse_neg i hij n hx).symm

end Weyl
end CatLib.QuantumGroup.Lusztig.WeightModule
