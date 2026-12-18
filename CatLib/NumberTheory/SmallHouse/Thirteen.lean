/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:32:04 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.SixTerms
public import CatLib.NumberTheory.SmallHouse.TwoRoots
public import CatLib.NumberTheory.SmallHouse.Reduction

/-! # Eliminating thirteen outside the quadratic cases -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {x w : ℂ} {a : Fin 13 → ℂ}

theorem Sample.uniform_thirteen (A : Sample (m*13)) (hm : 0 < m) (hd : ¬ 13 ∣ m)
    (hw : IsPrimitiveRoot w 13) (ha : ∀ i, a i ∈ R m) (e : x = eval w a)
    (mass : A.mass x < 23/6) (k : (supportOf a).card = 6 ∨ (supportOf a).card = 7) :
    (∀ i ∈ supportOf a, ∀ j ∈ supportOf a, a i = a j) ∧
    (∀ i ∈ supportOf a, IsOfFinOrder (a i)) := by
  have mem (i) := ring_mono (dvd_mul_right m 13) (ha i)
  have l := A.support_lb mem
  have h := A.distance_formula hm (by decide) hd dvd_rfl ha hw e
  have nn : 0 ≤ A.energy a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => A.mass_nonneg _
  have same (i) (hi : i ∈ supportOf a) (j) (hj : j ∈ supportOf a) : a i = a j := by
    by_contra ne
    have g := A.energy_gap mem hi hj ne
    rcases k with k|k <;> rw [k] at g h l <;> norm_num at g h l <;> linarith
  refine ⟨same,fun i hi => A.torsion_of_mass_lt hm (dvd_mul_right m 13) (ha i)
    (mem_filter.mp hi).2 ?_⟩
  rw [sum_congr (s₁ := supportOf a) rfl (show ∀ j ∈ supportOf a,
    A.mass (a j) = A.mass (a i) from fun j hj => by rw [same j hj i hi]),
    sum_const,nsmul_eq_mul] at h
  rcases k with k|k <;> rw [k] at h <;> norm_num at h <;> linarith

theorem Small.thirteen (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m) (hd : ¬ 13 ∣ m)
    (hx : x ∈ R (m*13)) : x ∈ R m ∨ (minpoly ℤ (x^2)).natDegree ≤ 2 := by
  have prime : Nat.Prime 13 := by decide
  obtain ⟨A⟩ := sample (Nat.mul_pos hm prime.pos)
  have mass := small.mass h5 A hx
  obtain ⟨w,a,hw,ha,e,k,_⟩ := A.few hm prime hd hx mass
  by_cases low : (supportOf a).card ≤ 5
  · exact .inl (small.support_gap hm prime (.inr rfl) hd hx hw ha e A mass low)
  right
  have six {b : Fin 13 → ℂ} (hb : ∀ i, b i ∈ R m) (eq : x = eval w b)
      (card : (supportOf b).card = 6) : (minpoly ℤ (x^2)).natDegree ≤ 2 := by
    obtain ⟨same,unit⟩ := A.uniform_thirteen hm hd hw hb eq mass (.inl card)
    exact small.six_degree hm hd hx hw hb eq card same unit
  by_cases k6 : (supportOf a).card = 6
  · exact six ha e k6
  have k7 : (supportOf a).card = 7 := by omega
  obtain ⟨same,_⟩ := A.uniform_thirteen hm hd hw ha e mass (.inr k7)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (supportOf a).card by omega)
  apply six (fun j => sub_mem (ha j) (ha i)) (e.trans (shift prime hw a (a i)))
  rw [complement _ (mem_filter.mp hi).2 (fun j hj => same j hj i hi),card_compl,
    Fintype.card_fin,k7]

theorem reduce_thirteen {d : ℝ} (h : IsCyclotomicInteger (d:ℂ))
    (maximal : ∀ σ : Aut, ‖σ (d:ℂ)‖ ≤ d) (lo : 2 < d) (hi : d ≤ 76/33) :
    Exceptional d ∨ (d : ℂ) ∈ R 4620 := by
  rcases reduction h maximal lo hi with l|l
  · exact .inl l
  have s : Small (d:ℂ) := ⟨Complex.conj_ofReal _,by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact lo,fun σ => (maximal σ).trans hi⟩
  by_cases h5 : (d:ℂ)^2 = 5
  · have v : d^2 = 5 := by exact_mod_cast h5
    exact .inl (.inl (.inr (.inl (by rw [← v,Real.sqrt_sq (by linarith)]))))
  rcases s.thirteen h5 (by decide : 0 < 4620) (by decide) l with e|deg
  · exact .inr e
  exact .inl (.inl (quadratic h maximal lo hi deg))

end CatLib.CyclotomicMean
