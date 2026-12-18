/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:14:13 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.NinthRoot
public import CatLib.NumberTheory.SmallHouse.Cassels

/-! # Removing the factor nine from the conductor -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {m : ℕ} {x : ℂ}

theorem Rotation.third_turn (T : Rotation m 3 x) (small : Small x) (h5 : x^2 ≠ 5)
    (hd : 3 ∣ m) : x ∈ R m := by
  have inv : conj T.r = T.r^2 := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one T.prim.pow_eq_one (by decide))]
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact T.prim.pow_eq_one)).symm
  let c := T.b 0
  let z := T.b 1
  have rc : conj c = c := T.coeff small (by simp)
  have two : conj z = T.b 2 := T.coeff small (by
    change conj (T.r^1) = T.r^2
    rw [pow_one,inv])
  have e : x = c + (z + conj z) := T.sum.trans (by rw [Fin.sum_univ_three,two]; unfold c z; ring)
  have zm : z ∈ R (m*3) := T.mem _
  have cm : c ∈ R (m*3) := T.mem _
  have rm : T.r ∈ R (m*3) := ring_mono (dvd_mul_left 3 m) (root_mem T.prim.pow_eq_one)
  by_cases nz : z = 0
  · have base : c ∈ R m := by simpa [c] using T.lower 0 1 (by decide)
    have h : x = c := e.trans (by simp [nz])
    exact h.symm ▸ base
  have bound (σ : Aut) (k : ℕ) :
      ‖σ c + (σ T.r ^k * σ z + conj (σ T.r ^k * σ z))‖ ≤ 76/33 := by
    have f : eval (T.r^k) T.b = c + (T.r^k*z + conj (T.r^k*z)) := by
      rw [eval,Fin.sum_univ_three,map_mul,two,map_pow,inv,pow_right_comm T.r 2 k]
      change (T.r^k)^0*c + (T.r^k)^1*z + (T.r^k)^2*T.b 2 = _
      rw [pow_zero,one_mul,pow_one,add_assoc]
    have b := T.bound small σ k
    rw [f,map_add,map_add,← conj_comm T.top (mul_mem (pow_mem rm k) zm),map_mul,map_pow] at b
    exact b
  exfalso
  by_cases ne : c = 0
  · have h : z * conj z ≠ 1 := by
      intro he
      have u : ‖z‖ = 1 := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one,Complex.ofReal_inj] at he
        nlinarith [norm_nonneg z]
      apply small.big.not_ge
      rw [e,ne,zero_add]
      exact (norm_add_le _ _).trans (by simp [u]; norm_num)
    obtain ⟨σ,h⟩ := large_squared T.top zm nz h
    exact (triangle_centered (T.prim.map_of_injective σ.injective)
      ((_root_.map_ne_zero σ).mpr nz) (fun k => by simpa [ne] using bound σ k)).not_ge h
  obtain ⟨A⟩ := sample T.top
  have mass := small.mass h5 A T.xm
  have mc : A.mass (T.b 2) = A.mass z := by
    rw [← two]
    exact A.mass_perm (Complex.conjAe.restrictScalars ℚ) zm
  rw [T.mass,Fin.sum_univ_three,mc] at mass
  have tor : IsOfFinOrder z := by
    apply A.torsion_of_mass_lt T.top dvd_rfl zm nz
    change A.mass c + A.mass z + A.mass z < 23/6 at mass
    linarith [A.one_le_mass cm ne]
  have one : c*conj c = 1 := by
    by_contra h
    obtain ⟨σ,high⟩ := large_squared T.top cm ne h
    have b := triangle_shifted (T.prim.map_of_injective σ.injective) ((_root_.map_ne_zero σ).mpr nz)
      (show conj (σ c) = σ c by rw [conj_comm T.top cm,rc]) (bound σ)
    rw [torsion_norm tor] at b
    nlinarith [norm_nonneg (σ c)]
  rw [rc,← sq] at one
  have tc := isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,one⟩
  obtain ⟨τ,fix,act⟩ := T.move 1
  have dvd := nine_dvd (tc.mul tor) T.prim hd τ fix (by
    have a : τ c = c := by simpa [c] using act 0
    have b : τ z = T.r*z := by simpa [z] using act 1
    rw [map_mul,a,b,mul_left_comm])
  obtain ⟨σ,b⟩ := ninth_large (tc.mul tor) dvd
  have eq : 1 + (c*z + conj (c*z)) = c*x := by
    rw [map_mul,rc]
    linear_combination -one - c * e
  rw [eq,map_mul,norm_mul,torsion_norm tc,one_mul] at b
  exact b.not_ge (small.bound σ)

theorem Small.remove_nine (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m) (hd : 3 ∣ m)
    (hx : x ∈ R (m*3)) : x ∈ R m := by
  obtain ⟨T⟩ := rotation hm (by decide : 0 < 3)
    (fun k => (show m.Coprime (1+m*k) by simp).coprime_dvd_left hd) hx
  exact T.third_turn small h5 hd

end CatLib.CyclotomicMean
