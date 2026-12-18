/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:02:02 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.SquareDivisors

/-! # Small orders outside the two-prime square divisor bound -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def SmallOrder (n : ℕ) : Prop := n < 1800 ∨ (Odd n ∧ n < 33075)

private theorem square_parts : ∀ m : Fin 182,
    1 < m.val → (m.val < 43 ∨ m.val % 2 = 1) → m.val ≠ 30 → m.val ≠ 105 → m.val ≠ 42 → m.val ≠ 165 →
      m.val.Prime ∨ ∃ p : Fin 14, ∃ q : Fin 61, p.val.Prime ∧ q.val.Prime ∧ m.val ∣ p.val ^ 7 * q.val ^ 7 := by
  decide +kernel

theorem square_decomposition (n : ℕ) (hn : 0 < n) :
    ∃ m c : ℕ, n = m^2 * c ∧ Squarefree c := by
  let S := (Finset.range (n+1)).filter fun m => m^2 ∣ n
  have mem (m : ℕ) (h : m^2 ∣ n) : m ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,h⟩
    have le := Nat.le_of_dvd hn h
    nlinarith
  have one := mem 1 (by simp)
  let m := S.max' ⟨1,one⟩
  obtain ⟨c,hc⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨1,one⟩)).2
  change n = m^2 * c at hc
  refine ⟨m,c,hc,?_⟩
  rintro a ⟨b,eq⟩
  have le : m*a ≤ m := Finset.le_max' S _ (mem (m*a) ⟨b,by rw [hc,eq]; ring⟩)
  have pos : 0 < m := Finset.le_max' S 1 one
  have nz : a ≠ 0 := by rintro rfl; simp [eq] at hc; omega
  exact Nat.isUnit_iff.mpr (by
    have := (Nat.le_of_mul_le_mul_left (show m*a ≤ m*1 by simpa using le) pos)
    omega)

theorem small_order_cases {n : ℕ} (hn : 0 < n) (small : SmallOrder n) :
    (n = 900 ∨ n = 1764 ∨ n = 11025 ∨ n = 27225) ∨ ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧
      ∀ d : ℕ, d^2 ∣ n → d ∣ p^a*q^b := by
  obtain ⟨m,c,h,sq⟩ := square_decomposition n hn
  have le := Nat.le_of_dvd hn (show m^2 ∣ n from ⟨c,h⟩)
  have cp : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  have mp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  have h1 : m < 43 ∨ m % 2 = 1 := by
    rcases small with s|⟨s,_⟩
    · left; nlinarith
    · right
      rw [h,Nat.odd_mul,Nat.odd_pow_iff (by decide : 2 ≠ 0)] at s
      exact Nat.odd_iff.mp s.1
  have h2 : m < 182 := by
    have r : n < 33075 := small.elim (by omega) And.right
    nlinarith
  by_cases t : m = 30
  · subst m; norm_num at h
    rcases small with s|⟨⟨z,s⟩,_⟩ <;> omega
  by_cases u : m = 105
  · subst m; norm_num at h
    rcases small with s|⟨⟨z,s⟩,r⟩ <;> omega
  by_cases v : m = 42
  · subst m; norm_num at h
    rcases small with s|⟨⟨z,s⟩,_⟩ <;> omega
  by_cases w : m = 165
  · subst m; norm_num at h
    rcases small with s|⟨⟨z,s⟩,r⟩ <;> omega
  right
  have dv (d : ℕ) (hd : d^2 ∣ n) : d ∣ m^2 :=
    sq.dvd_of_squarefree_of_mul_dvd_mul_left (by rwa [← h,← pow_two])
  by_cases one : m = 1
  · exact ⟨2,2,0,0,Nat.prime_two,Nat.prime_two,fun d h => by simpa [one] using dv d h⟩
  rcases square_parts ⟨m,h2⟩ (by simpa using (show 1 < m by omega)) h1 t u v w with pr|⟨p,q,pp,pq,d⟩
  · exact ⟨m,m,2,0,pr,pr,fun a b => by simpa using dv a b⟩
  · refine ⟨p.val,q.val,14,14,pp,pq,fun a b => (dv a b).trans ?_⟩
    have g := pow_dvd_pow_of_dvd d 2
    rw [mul_pow,← pow_mul,← pow_mul] at g
    exact g

end CatLib.PrimeDegrees
