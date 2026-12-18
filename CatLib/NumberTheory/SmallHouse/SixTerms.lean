/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:31:15 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.ShortSupport
public import CatLib.NumberTheory.CyclotomicOutliers.Orbit

/-! # The two quadratic periods at thirteen -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
open Harmonic
variable {m : ℕ} {x w : ℂ} {a : Fin 13 → ℂ}

theorem Small.six_periods (small : Small x) (hm : 0 < m) (hd : ¬ 13 ∣ m)
    (hx : x ∈ R (m*13)) (hw : IsPrimitiveRoot w 13) (ha : ∀ i, a i ∈ R m)
    (e : x = eval w a) (six : (supportOf a).card = 6)
    (same : ∀ i ∈ supportOf a, ∀ j ∈ supportOf a, a i = a j)
    (unit : ∀ i ∈ supportOf a, IsOfFinOrder (a i)) (σ : Aut) :
    (σ x).re^2 = periodSum 1 3 4 ^ 2 ∨ (σ x).re^2 = periodSum 2 5 6 ^ 2 := by
  have prime : Nat.Prime 13 := by decide
  let u (i : Fin 13) := w^i.val
  have root (i) : u i ^13 = 1 := by unfold u; rw [pow_right_comm,hw.pow_eq_one,one_pow]
  have inj : Function.Injective u := fun i j h => Fin.ext (hw.pow_inj i.isLt j.isLt h)
  have paired : Paired (supportOf a) u a := fun i hi =>
    partner (s := supportOf a) prime.pos root inj (b := a)
      (fun k hk ok => (small.translates hm prime hd hx hw ha e k hk (ok (by decide))).1)
      (by omega) hi (mem_filter.mp hi).2
  obtain ⟨i,hi,j,hj,t,pi,_,aj,ts,_,_,ct,pt,_,f⟩ :=
    paired.peel prime (by decide) root inj hm ha (by omega)
  obtain ⟨l,hl,_,_,r,pl,_,_,rt,_,_,cr,pr,_,g⟩ :=
    pt.peel prime (by decide) root inj hm ha (by omega)
  obtain ⟨d,hd',_,_,s,pd,_,_,_,_,_,cs,_,_,h⟩ :=
    pr.peel prime (by decide) root inj hm ha (by omega)
  have sign := signed_unit (aj.symm.trans (same j hj i hi)) (unit i hi)
  let y (k) := tone (σ (u i)) 1 k + tone (σ (u l)) 1 k + tone (σ (u d)) 1 k
  have step (k) : (σ (wave (supportOf a) u a k)).re ^2 = (y k)^2 := by
    rw [f,g,h,card_eq_zero.mp (show s.card = 0 by omega),same l (ts hl) i hi,
      same d (ts (rt hd')) i hi]
    rcases sign with z|z <;> simp [y,z,wave,tone] <;> ring
  have b (k) (hk : k < 13) (ne : k ≠ 0) : |y k| ≤ 76/33 := by
    have t := step k
    have eq := congrArg Real.sqrt t
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs] at eq
    rw [← eq]
    exact small.translate_re hm prime hd hw ha e σ k hk ne
  have z : wave (supportOf a) u a 1 = x := by unfold u; rw [wave_eval,pow_one,e]
  rw [← z,step]
  exact (periods (pi.map_of_injective σ.injective) (pl.map_of_injective σ.injective)
    (pd.map_of_injective σ.injective) b).imp (fun l => congrArg (· ^ 2) l)
      (fun l => congrArg (· ^ 2) l)

theorem Small.six_degree (small : Small x) (hm : 0 < m) (hd : ¬ 13 ∣ m)
    (hx : x ∈ R (m*13)) (hw : IsPrimitiveRoot w 13) (ha : ∀ i, a i ∈ R m)
    (e : x = eval w a) (six : (supportOf a).card = 6)
    (same : ∀ i ∈ supportOf a, ∀ j ∈ supportOf a, a i = a j)
    (unit : ∀ i ∈ supportOf a, IsOfFinOrder (a i)) :
    (minpoly ℤ (x^2)).natDegree ≤ 2 := by
  have pos : 0 < m*13 := by omega
  have int := (integral pos hx).pow 2
  rw [← orbit_degree int]
  refine le_trans (card_le_card (t := {((periodSum 1 3 4 ^ 2 : ℝ) : ℂ),
      ((periodSum 2 5 6 ^ 2 : ℝ) : ℂ)}) ?_) (card_le_two)
  intro y hy
  obtain ⟨σ,rfl⟩ := (mem_orbit int).mp hy
  have real := (conj_comm pos hx σ).trans (congrArg σ small.real)
  rw [map_pow,← Complex.conj_eq_iff_re.mp real,← Complex.ofReal_pow,mem_insert,mem_singleton]
  exact (small.six_periods hm hd hx hw ha e six same unit σ).imp
    (congrArg Complex.ofReal) (congrArg Complex.ofReal)

end CatLib.CyclotomicMean
