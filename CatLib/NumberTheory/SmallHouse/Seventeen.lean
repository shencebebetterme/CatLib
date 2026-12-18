/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:05:40 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.StripPair
public import CatLib.NumberTheory.SmallHouse.LargeSupport

/-! # Exclusion of every prime from seventeen on -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {m p : ℕ} {x w : ℂ} {a : Fin p → ℂ}

theorem wave_eval (w : ℂ) (a : Fin p → ℂ) (k : ℕ) :
    wave (supportOf a) (fun i => w^i.val) a k = eval (w^k) a := by
  rw [wave,eval]
  refine (sum_congr rfl ?_).trans (sum_subset (filter_subset _ _) ?_)
  · intro i _
    rw [pow_right_comm]
  · intro i _ hi
    have z : a i = 0 := by simpa [supportOf] using hi
    rw [z,mul_zero]

theorem Small.translates (small : Small x) (hm : 0 < m) (prime : p.Prime)
    (hd : ¬ p ∣ m) (hx : x ∈ R (m*p)) (hw : IsPrimitiveRoot w p)
    (ha : ∀ i, a i ∈ R m) (e : x = eval w a) (k : ℕ) (hk : k < p) (ok : k ≠ 0) :
    let z := wave (supportOf a) (fun i => w^i.val) a k
    conj z = z ∧ ‖z‖ ≤ 76/33 := by
  obtain ⟨σ,h⟩ := fresh_cover hm prime hd hw ha e k hk ok
  dsimp only
  rw [wave_eval,← h,conj_comm (Nat.mul_pos hm prime.pos) hx,small.real]
  exact ⟨rfl,small.bound σ⟩

theorem Small.large_prime (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m)
    (prime : p.Prime) (hp : 17 ≤ p) (hx : x ∈ R (m*p)) : x ∈ R m := by
  by_cases hd : p ∣ m
  · exact small.repeated h5 hm prime (by omega) hd hx
  obtain ⟨A⟩ := sample (Nat.mul_pos hm prime.pos)
  have mass := small.mass h5 A hx
  obtain ⟨w,a,hw,ha,e,le,_⟩ := A.few hm prime hd hx mass
  apply small.fresh hm prime (by omega) hd hw ha e
  by_contra! big
  obtain ⟨unit,patterns⟩ := A.large_support hm prime hd dvd_rfl ha hw e mass hp big le
  let u (i : Fin p) := w^i.val
  have root (i) : u i ^p = 1 := by unfold u; rw [pow_right_comm,hw.pow_eq_one,one_pow]
  have inj : Function.Injective u := fun i j h => Fin.ext (hw.pow_inj i.isLt j.isLt h)
  have all := small.translates hm prime hd hx hw ha e
  have paired : Harmonic.Paired (supportOf a) u a := fun i hi =>
    partner (s := supportOf a) prime.pos root inj (b := a)
      (fun k hk ok => (all k hk (ok (by omega))).1) (by omega) hi (mem_filter.mp hi).2
  exact Harmonic.four_five prime hp root inj paired (fun i hi => unit_norm (unit i hi)) patterns
    (fun k hk ok => (all k hk ok).2)

end CatLib.CyclotomicMean
