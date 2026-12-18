/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:11:43 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Midpoint

/-! # Removing the factor eight from the conductor -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {m : ℕ} {x : ℂ}

private theorem quarter {r z : ℂ} (h : r^2 = -1) (u : ‖r‖ = 1) :
    (z + conj z)^2 + (r*z + conj (r*z))^2 = 4*(z*conj z) := by
  have e : conj r = -r := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (u.trans_ne one_ne_zero))
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u,one_pow,Complex.ofReal_one,
      mul_neg,← sq,h,neg_neg]
  rw [map_mul,e]
  linear_combination (z-conj z)^2 * h

theorem Rotation.quarter_turn (T : Rotation m 4 x) (small : Small x) (h5 : x^2 ≠ 5) :
    x ∈ R (m*2) ∨ (x^2)^2-6*x^2+4 = 0 := by
  have h : T.r^2 = -1 := (show IsPrimitiveRoot (T.r^2) 2 from T.prim.pow (by decide) rfl).eq_neg_one_of_two_right
  have u := Complex.norm_eq_one_of_pow_eq_one T.prim.pow_eq_one (by decide)
  have c0 : conj (T.b 0) = T.b 0 := T.coeff small (by simp)
  have c2 : conj (T.b 2) = T.b 2 := T.coeff small (by
    change conj (T.r^2) = T.r^2
    rw [h,map_neg,map_one])
  have c3 : conj (T.b 1) = T.b 3 := T.coeff small (by
    change conj (T.r^1) = T.r^3
    rw [pow_one,← Complex.inv_eq_conj u]
    symm
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact T.prim.pow_eq_one))
  have e := T.sum
  rw [Fin.sum_univ_four,← c3] at e
  by_cases nz : T.b 1 = 0
  · left
    have a := T.lower 0 2 (by decide)
    have b := T.lower 2 2 (by decide)
    simp only [nz,map_zero,add_zero] at e
    exact e.symm ▸ add_mem a b
  right
  obtain ⟨A⟩ := sample T.top
  have one : T.b 0 = 0 ∨ T.b 2 = 0 := by
    by_contra! no
    have n3 : T.b 3 ≠ 0 := by rw [← c3]; simpa using nz
    have le := small.mass h5 A T.xm
    rw [T.mass,Fin.sum_univ_four] at le
    linarith [A.one_le_mass (T.mem 0) no.1,A.one_le_mass (T.mem 1) nz,
      A.one_le_mass (T.mem 2) no.2,A.one_le_mass (T.mem 3) n3]
  let c := T.b 0 + T.b 2
  let z := T.b 1
  let y := z + conj z
  have cm : c ∈ R (m*4) := add_mem (T.mem _) (T.mem _)
  have zm : z ∈ R (m*4) := T.mem _
  have ym : y ∈ R (m*4) := add_mem zm (conj_mem zm)
  have d : x = c + y := e.trans (by unfold c y z; ring)
  obtain ⟨τ,_,act⟩ := T.move 1
  obtain ⟨ρ,_,half⟩ := T.move 2
  have s : τ z = T.r*z := by simpa [z] using act 1
  have k : ρ z = -z := by simpa [z,h] using half 1
  have r : τ c = c ∨ τ c = -c := by
    have a : τ (T.b 0) = T.b 0 := by simpa using act 0
    have b : τ (T.b 2) = -(T.b 2) := by
      have g := act 2
      change τ (T.b 2) = (T.r^1)^2*T.b 2 at g
      simpa [h] using g
    unfold c
    rw [map_add,a,b]
    rcases one with q|q <;> simp [q]
  have fixed : ρ c = c := by
    have a : ρ (T.b 0) = T.b 0 := by simpa using half 0
    have b : ρ (T.b 2) = T.b 2 := by
      have g := half 2
      change ρ (T.b 2) = (T.r^2)^2*T.b 2 at g
      simpa [h] using g
    unfold c
    rw [map_add,a,b]
  have neg : ρ y = -y := by
    unfold y
    rw [map_add,← conj_comm T.top zm,k,map_neg,neg_add]
  have sqs : y^2 + τ y ^2 = 4*(z*conj z) := by
    unfold y
    rw [map_add,← conj_comm T.top zm,s]
    exact quarter h u
  have zero := small.no_shift T.top cm zm ym (by simp [c,c0,c2]) (by simp [y,add_comm])
    nz d τ r ρ fixed neg sqs
  have eq : x = y := by rw [d,zero,zero_add]
  apply small.opposite T.top T.xm zm nz τ
  · rw [map_mul,← conj_comm T.top zm,s,map_mul,mul_mul_mul_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,u,one_pow,Complex.ofReal_one,one_mul]
  · rw [map_pow,eq]
    exact sqs

theorem Small.remove_eight (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m) (even : 2 ∣ m)
    (hx : x ∈ R (m*4)) : x ∈ R (m*2) ∨ (x^2)^2-6*x^2+4 = 0 := by
  obtain ⟨T⟩ := rotation hm (by decide : 0 < 4) (fun k => by
    rw [show 4 = 2^2 by decide,Nat.coprime_pow_left_iff (by decide)]
    exact (show m.Coprime (1+m*k) by simp).coprime_dvd_left even) hx
  exact T.quarter_turn small h5

end CatLib.CyclotomicMean
