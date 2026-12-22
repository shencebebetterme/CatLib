/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:15:44 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeCKernel

/-! # Initial intervals of powers on the unit circle and their complements -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
namespace Near
variable {w : ℂ} {m r : ℕ}
variable (h : IsPrimitiveRoot w (2*m))

theorem inverse {x : ℂ} (hx : Near w r x) : Near w r x⁻¹ := by
  obtain ⟨i,a,b,g⟩ := hx
  refine ⟨i,a,b,?_⟩
  rcases g with rfl | rfl <;> simp

include h

theorem half (hm : 0 < m) : w^m = -1 := by
  have e : (w ^ m)^2 = 1^2 := by rw [← pow_mul,Nat.mul_comm,h.pow_eq_one,one_pow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
    (h.pow_ne_one_of_pos_of_lt hm.ne' (by omega))

theorem pow_iff (hr : r < m) {a : ℕ} (ha : a < 2*m) :
    Near w r (w^a) ↔ 1 ≤ a ∧ a ≤ r ∨ 2*m-r ≤ a := by
  have inv (j : ℕ) (le : j ≤ r) : (w^j)⁻¹ = w^(2*m-j) :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add,Nat.add_sub_of_le (by omega),h.pow_eq_one])
  constructor
  · rintro ⟨j,lo,hi,e|e⟩
    · have := h.pow_inj ha (by omega) e
      omega
    · rw [inv j hi] at e
      have := h.pow_inj ha (by omega) e
      omega
  · rintro (⟨lo,hi⟩|hi)
    · exact ⟨a,lo,hi,.inl rfl⟩
    · refine ⟨2*m-a,by omega,by omega,.inr ?_⟩
      rw [inv _ (by omega),Nat.sub_sub_self ha.le]

theorem neg_pow_iff (hr : r < m) {a : ℕ} (ha : a < 2*m) :
    Near w r (-(w^a)) ↔ m-r ≤ a ∧ a ≤ m+r ∧ a ≠ m := by
  by_cases e : a < m
  · rw [← neg_one_mul,← half h (by omega),← pow_add,pow_iff h hr (by omega)]
    omega
  · have eq : -(w^a) = w^(a-m) := by
      conv_lhs => rw [← Nat.add_sub_of_le (show m ≤ a by omega),pow_add,half h (by omega)]
      simp
    rw [eq,pow_iff h hr (by omega)]
    omega

theorem complement {n k : ℕ} (hm : m = k+(n+1)) {x : ℂ}
    (hx : x^(2*m)=1) (ne : x^2 ≠ 1) : Near w k x ↔ ¬ Near w n (-x) := by
  let : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨a,ha,rfl⟩ := h.eq_pow_of_pow_eq_one hx
  have p : a ≠ 0 := by rintro rfl; simp at ne
  have q : a ≠ m := by rintro rfl; rw [half h (by omega)] at ne; norm_num at ne
  rw [pow_iff h (by omega) ha,neg_pow_iff h (by omega) ha]
  omega

theorem shrink {n k : ℕ} (hm : m = k+(n+1)) (σ : ℂ ≃+* ℂ) {s : ℂ} (hs : s*s=1)
    (fix : ∀ x : ℂ, x ≠ 0 → (Near w n x ↔ Near w n (s * σ x))) {i : ℕ}
    (lo : 1 ≤ i) (hi : i ≤ min n k) :
    Near w (min n k) (s * σ w ^ i) := by
  have nw : w ≠ 0 := (h.isUnit (by omega)).ne_zero
  have p : i < m := by omega
  rw [← map_pow]
  rcases le_total n k with e|e
  · rw [min_eq_left e,← fix _ (pow_ne_zero i nw)]
    exact ⟨i,lo,by omega,Or.inl rfl⟩
  rw [min_eq_right e]
  have sq : s^2 = 1 := by rw [pow_two,hs]
  have hv : (s * σ (w^i))^(2*m) = 1 := by
    rw [mul_pow,pow_mul s,sq,one_pow,one_mul,← map_pow,← pow_mul, Nat.mul_comm i,
      pow_mul,h.pow_eq_one,one_pow,map_one]
  have ne : (s * σ (w^i))^2 ≠ 1 := by
    rw [mul_pow,sq,one_mul,← map_pow,← pow_mul]
    exact fun t => h.pow_ne_one_of_pos_of_lt (by omega : i*2 ≠ 0) (by omega)
      (σ.injective (t.trans (map_one σ).symm))
  rw [complement h hm hv ne,← mul_neg,← map_neg,← fix _ (neg_ne_zero.mpr (pow_ne_zero i nw)),
    neg_pow_iff h (by omega) (by omega)]
  omega

end Near
end CatLib.WZW
