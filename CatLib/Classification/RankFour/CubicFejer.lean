module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # The order-seven Fejér bound on cubic twist atoms

Only the even moments of orders two through twelve enter the estimate.
It therefore suffices to fix the corresponding six indicator fields.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open scoped ComplexConjugate

private def sevenSum (z : ℂ) := 1+z+z^2+z^3+z^4+z^5+z^6

private theorem sevenSum_spectrum (z : ℂ) (unit : ‖z‖=1) :
    ‖sevenSum z‖^2 = 7 + 12*z.re + 10*(z^2).re + 8*(z^3).re +
      6*(z^4).re + 4*(z^5).re + 2*(z^6).re := by
  have nz : z≠0 := by intro h; simp [h] at unit
  have spec : sevenSum z * conj (sevenSum z) =
      7 + 6*(z+conj z) + 5*(z^2+conj (z^2)) + 4*(z^3+conj (z^3)) +
      3*(z^4+conj (z^4)) + 2*(z^5+conj (z^5)) + (z^6+conj (z^6)) := by
    simp only [sevenSum,map_add,map_one,map_pow,←Complex.inv_eq_conj unit,inv_pow]
    field_simp
    ring
  rw [Complex.mul_conj'] at spec
  simp only [Complex.add_conj] at spec
  apply Complex.ofReal_injective
  push_cast at spec ⊢
  linear_combination spec

/-- A positive atomic measure of mass three on the circle whose first six
moments have real part one assigns at most `9/7` to the point one. -/
theorem cubic_circle_atom_bound {ι : Type*} [Fintype ι] (w : ι→ℝ) (z : ι→ℂ)
    (nonneg : ∀ i,0≤w i) (unit : ∀ i,‖z i‖=1) (mass : ∑ i,w i=3)
    (mom : ∀ k : ℕ,1≤k → k≤6 → ∑ i,w i*((z i)^k).re=1) :
    (∑ i,if z i=1 then w i else 0) ≤ 9/7 := by
  classical
  have first : ∑ i,w i*(z i).re=1 := by simpa using mom 1 le_rfl (by decide)
  have point (i) :
      49 * (if z i=1 then w i else 0) ≤ w i * ‖sevenSum (z i)‖^2 := by
    by_cases h : z i=1
    · rw [ite_eq_left h,h]
      norm_num [sevenSum,mul_comm]
    · rw [ite_eq_right h,mul_zero]
      exact mul_nonneg (nonneg i) (sq_nonneg _)
  have expansion (i) : w i * ‖sevenSum (z i)‖^2 =
      7*w i+12*(w i*(z i).re)+10*(w i*((z i)^2).re)+8*(w i*((z i)^3).re)+
      6*(w i*((z i)^4).re)+4*(w i*((z i)^5).re)+2*(w i*((z i)^6).re) := by
    rw [sevenSum_spectrum _ (unit i)]
    ring
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  simp only [expansion,Finset.sum_add_distrib,←Finset.mul_sum,mass,first,
    mom 2 (by decide) (by decide),mom 3 (by decide) (by decide),
    mom 4 (by decide) (by decide),mom 5 (by decide) (by decide),
    mom 6 (by decide) (by decide)] at le
  linarith

/-- A positive atomic measure of mass three on the circle whose first six
even moments have real part one assigns at most `9/7` to `{1,-1}`. -/
theorem cubic_twist_atom_bound {ι : Type*} [Fintype ι] (w : ι→ℝ) (z : ι→ℂ)
    (nonneg : ∀ i,0≤w i) (unit : ∀ i,‖z i‖=1) (mass : ∑ i,w i=3)
    (mom : ∀ k : ℕ,1≤k → k≤6 → ∑ i,w i*((z i)^(2*k)).re=1) :
    (∑ i,if (z i)^2=1 then w i else 0) ≤ 9/7 := by
  apply cubic_circle_atom_bound w (fun i => z i^2) nonneg (fun i => by simp [unit]) mass
  exact fun k lo hi => by simpa only [←pow_mul] using mom k lo hi

end CatLib.RankFour
