/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:07:59 +08:00
-/
module

public import CatLib.NumberTheory.TwistPowerAverage

/-! # Symmetrizing a weighted root-of-unity moment -/
@[expose] public section
noncomputable section
namespace CatLib

/-- A fixed moment at every signed-residue representative gives a moment
of the uniformly powered twists against the field traces of the weights.
The automorphisms may move the twists. -/
theorem twistWeightAverage {N : ℕ} [NeZero N] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (p : (ZMod N)ˣ→ℕ) (same : ∀ u,((p u:ℕ):ZMod N)=u ∨ ((p u:ℕ):ZMod N)= -u)
    (τ : ι'→(ℂ ≃ₐ[ℚ] ℂ)) (W z : ι→ℂ) (root : ∀ b,z b^N=1)
    (real : ∀ i b,(τ i (W b)).im=0) (k : ℕ)
    (moment : ∀ u,∑ i,τ i (∑ b,W b * z b^(k*p u))=1) :
    (∑ b,(∑ i,(τ i (W b)).re) *
      (∑ u : (ZMod N)ˣ,(((z b)^(u:ZMod N).val)^k).re))=Fintype.card (ZMod N)ˣ := by
  classical
  let c (i : ι') (b : ι) := (τ i (W b)).re
  let y (b : ι) := z b^k
  have one (u : (ZMod N)ˣ) : (∑ i,∑ b,c i b*((τ i (y b))^(p u)).re)=1 := by
    have h := congrArg Complex.re (moment u)
    simpa only [c,y,pow_mul,map_sum,map_mul,map_pow,Complex.re_sum,Complex.mul_re,real,zero_mul,
      sub_zero,Complex.one_re] using h
  have tr (i : ι') (b : ι) :
      (∑ u : (ZMod N)ˣ,((τ i (y b))^(p u)).re)=∑ u : (ZMod N)ˣ,(((z b)^(u:ZMod N).val)^k).re := by
    have hy : y b^N=1 := by rw [show y b=z b^k from rfl,pow_right_comm,root,one_pow]
    rw [twistPowerAverage_signed hy p same]
    simp only [y,pow_right_comm (z b) k]
  calc
    _ = ∑ b,∑ i,∑ u : (ZMod N)ˣ,c i b*((τ i (y b))^(p u)).re := by
      simp only [←Finset.mul_sum,tr,Finset.sum_mul,c]
    _ = ∑ u : (ZMod N)ˣ,∑ i,∑ b,c i b*((τ i (y b))^(p u)).re := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

end CatLib
