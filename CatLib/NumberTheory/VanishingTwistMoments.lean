/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:24:28 +08:00
-/
module

public import CatLib.NumberTheory.PositiveTwistMoments

/-! # Atom bounds from consecutive vanishing Fourier coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.TwistMoments
open scoped ComplexConjugate
variable {I : Type*} [Fintype I]

/-- If the first `m` Fourier moments vanish, the geometric polynomial on
`m+1` frequencies bounds the mass at each phase by `1/(m+1)` of the total mass. -/
theorem atom_bound_of_vanishing (w : I → ℝ) (z : I → ℂ) (positive : ∀ i,0≤w i)
    (unit : ∀ i,‖z i‖=1) (m : ℕ)
    (vanish : ∀ n,0<n → n≤m → (∑ i,(w i:ℂ)*z i^n)=0)
    (s : Finset I) (v : ℂ) (circ : ‖v‖=1) (at_phase : ∀ i∈s,z i=v) :
    (m+1:ℕ)*(∑ i∈s,w i) ≤ ∑ i,w i := by
  classical
  let y (i) := v⁻¹*z i
  have vy : v≠0 := fun h => by simp [h] at circ
  have uy (i) : ‖y i‖=1 := by simp [y,circ,unit]
  have moments (n) (lo : 0<n) (hi : n≤m) : fourierMoment w y (n:ℤ)=0 := by
    simp only [fourierMoment,y,zpow_natCast,mul_pow]
    simp_rw [mul_left_comm (w _:ℂ) (v⁻¹^n),←Finset.mul_sum,vanish n lo hi,mul_zero]
  have opposite (n : ℤ) : fourierMoment w y (-n) = conj (fourierMoment w y n) := by
    simp only [fourierMoment,map_sum,map_mul,Complex.conj_ofReal,map_zpow₀,zpow_neg,
      ←Complex.inv_eq_conj (uy _),inv_zpow]
  let k (a : Fin (m+1)) : ℤ := a.val
  have off (a b : Fin (m+1)) (lt : b<a) : fourierMoment w y (k a-k b)=0 := by
    have idx : k a-k b=((a.val-b.val:ℕ):ℤ) := by dsimp [k]; omega
    rw [idx]; exact moments _ (by omega) (by omega)
  have gram (a b : Fin (m+1)) : fourierMoment w y (k a-k b)=
      if b=a then ((∑ i,w i : ℝ):ℂ) else 0 := by
    rcases lt_trichotomy a b with h|rfl|h
    · rw [show k a-k b = -(k b-k a) by ring,opposite,off b a h]
      simp [h.ne.symm]
    · simp [fourierMoment]
    · simp [off a b h,h.ne]
  have bound := fourier_atom_bound w y positive uy (fun _ : Fin (m+1) => 1) k s 1
    (fun i hi => by simp [y,at_phase i hi,vy])
  simp only [one_zpow,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,map_one,one_mul,gram,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at bound
  norm_num [Complex.norm_natCast,Complex.re_sum] at bound
  have nm : ‖(m:ℂ)+1‖=(m:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (m+1)
  push_cast at bound ⊢
  rw [nm] at bound
  apply le_of_mul_le_mul_left _ (by positivity : 0<(m:ℝ)+1)
  nlinarith only [bound]

end CatLib.TwistMoments
