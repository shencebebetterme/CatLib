/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:16:34 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Interval

/-! # Rigidity of a signed initial interval of roots of unity -/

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

theorem small_step (bound : 2*r < m) {b : ℕ} (lo : 1 < b) (hi : b ≤ r) :
    ∃ i, 1 ≤ i ∧ i ≤ r ∧ r < b*i ∧ b*i < m := by
  have p : r/b < r := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < b by omega)).mpr
    nlinarith
  have a := Nat.mod_add_div r b
  have t := Nat.mod_lt r (show 0 < b by omega)
  exact ⟨r/b+1,Nat.succ_pos _,p,by rw [Nat.mul_add]; omega,by rw [Nat.mul_add]; omega⟩

include h

theorem unsigned (bound : 2*r < m) {b : ℕ} (lo : 1 ≤ b) (hi : b ≤ r)
    (perm : ∀ i : ℕ, 1 ≤ i → i ≤ r → Near w r ((w^b)^i)) : b=1 := by
  by_contra e
  obtain ⟨i,ip,ir,lt,up⟩ := small_step bound (show 1 < b by omega) hi
  have t := perm i ip ir
  rw [← pow_mul,pow_iff h (by omega) (by omega)] at t
  omega

theorem negative (hr : 2 ≤ r) (bound : 2*r < m) {b : ℕ} (lo : 1 ≤ b) (hi : b ≤ r)
    (perm : ∀ i : ℕ, 1 ≤ i → i ≤ r → Near w r (-((-w^b)^i)))
    (ne : (-w^b)^3 ≠ 1) : r = 2 ∧ m = 5 := by
  have t := perm 2 (by omega) hr
  rw [even_two.neg_pow,← pow_mul,neg_pow_iff h (by omega) (by omega)] at t
  by_cases three : 3 ≤ r
  · have u := perm 3 (by omega) three
    rw [(by decide : Odd 3).neg_pow,neg_neg,← pow_mul,pow_iff h (by omega) (by omega)] at u
    omega
  by_contra e
  have mb : m=b*3 := by omega
  rw [(by decide : Odd 3).neg_pow,← pow_mul,← mb,half h (by omega),neg_neg] at ne
  exact ne rfl

theorem signed (hr : 2 ≤ r) (bound : 2*r < m) (σ : ℂ ≃+* ℂ) {s : ℂ} (hs : s*s=1)
    (perm : ∀ i : ℕ, 1 ≤ i → i ≤ r → Near w r (s * σ w ^ i)) :
    (s = 1 ∧ (σ w = w ∨ σ w = w⁻¹)) ∨ (s = -1 ∧ r = 2 ∧ m = 5) := by
  have ne : (σ w)^3 ≠ 1 := by
    rw [← map_pow]
    exact fun e => h.pow_ne_one_of_pos_of_lt (by decide : 3 ≠ 0) (by omega)
      (σ.injective (e.trans (map_one σ).symm))
  have a := perm 1 le_rfl (by omega)
  rw [pow_one] at a
  obtain ⟨b,lo,hi,eq⟩ := a
  have step : σ w = s * w^b ∨ (σ w)⁻¹ = s * w^b := by
    have inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
    rcases eq with e|e
    · exact Or.inl (by rw [← e,← mul_assoc,hs,one_mul])
    · right
      rw [← inv_inj,mul_inv_rev,inv_inv,inv,mul_comm,← e,← mul_assoc,hs,one_mul]
  have act (i : ℕ) (ip : 1 ≤ i) (ir : i ≤ r) : Near w r (s * (s*w^b)^i) := by
    rcases step with g|g
    · rw [← g]; exact perm i ip ir
    · have u := (perm i ip ir).inverse
      rwa [mul_inv_rev,inv_eq_of_mul_eq_one_right hs,← inv_pow,g,mul_comm] at u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2=1^2 by simp [sq,hs]) with eq|eq
  · subst s
    simp only [one_mul] at step act
    have v := unsigned h bound lo hi act
    rw [v,pow_one] at step
    exact Or.inl ⟨rfl,step.imp_right inv_eq_iff_eq_inv.mp⟩
  subst s
  simp only [neg_one_mul] at step act
  refine Or.inr ⟨rfl,negative h hr bound lo hi act ?_⟩
  rcases step with g|g
  · rwa [← g]
  · rwa [← g,inv_pow,ne_eq,inv_eq_one]

end Near
end CatLib.WZW
