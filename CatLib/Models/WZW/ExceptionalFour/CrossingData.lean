/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:12:26 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.SpinData
public import CatLib.Models.WZW.ExceptionalFour.ReconstructionData

/-! # Crossing coefficients in the path bases -/

@[expose] public section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Coef

def mu := root 9 - (root 1 - 1) - root 1 * root 15
def nu := root 18 - (root 1 - 1) - root 1 * root 6
def diag (a : Target) (i : Path) := (root 1 - 1) * f a i i

/-- Choose the upper off-diagonal entry one for two paths, and a
basis in which the vector projection has constant columns elsewhere.
For the returning paths the vacuum projection has constant columns. -/
def h (a : Target) (i j : Path) : Coef :=
  if active a i ∧ active a j then
    if paired a then
      if i = j then diag a i else if i < j then 1 else diag a i * diag a j + root 1
    else
      (if i = j then diag a i else 0) +
      if a = 6 then f a i j * (nu * w j + mu * (r i * p a j * (r j).recipro))
      else f a i j * (mu * p a j)
  else 0

noncomputable def H (a : Target) : Matrix Path Path ℂ := Matrix.of fun i j => (h a i j).val

theorem e1_val : (root 9).val = e1 := root_val 9
theorem e0_val : (root 18).val = e0 := root_val 18

theorem mu_val : mu.val = skein e1 := by
  have hi : (root 15).val = e1⁻¹ := by
    have := eq (x := root 15 * root 9) (y := 1) (by decide +kernel)
    rw [mul,one,e1_val] at this
    exact eq_inv_of_mul_eq_one_left this
  rw [mu,sub,sub,sub,mul,e1_val,root_one,one,hi,skein]

theorem nu_val : nu.val = skein e0 := by
  have hi : (root 6).val = e0⁻¹ := by
    have := eq (x := root 6 * root 18) (y := 1) (by decide +kernel)
    rw [mul,one,e0_val] at this
    exact eq_inv_of_mul_eq_one_left this
  rw [nu,sub,sub,sub,mul,e0_val,root_one,one,hi,skein]

theorem r_unit : ∀ i, unit (r i) = true := by decide +kernel
theorem eval_m (a : Target) (i j : Path) :
    (m a i j).val = ExceptionalFour.ratio a i j := m_val a i j
theorem eval_f (a : Target) (i j : Path) :
    (f a i j).val = ExceptionalFour.f a i j := f_val a i j
theorem eval_diag (a : Target) (i : Path) : (diag a i).val = g a i := by
  rw [diag,mul,sub,one,root_one,eval_f,g]

theorem ordinary (a : Target) (i j : Path) (ha : external a)
    (hi : active a i) (hj : active a j) :
    H a i j = (if i = j then g a i else 0) +
      ExceptionalFour.f a i j * (skein e1 * (p a j).val) := by
  obtain ⟨hn,hs⟩ := (show ∀ a, external a → ¬paired a ∧ a ≠ 6 by decide) a ha
  simp [H,h,hn,hs,hi,hj,apply_ite val,mu_val,eval_diag,eval_f]

theorem returning (i j : Path) :
    H 6 i j = (if i = j then g 6 i else 0) + ExceptionalFour.f 6 i j *
      (skein e0 * (w j).val + skein e1 * ((r i).val * (p 6 j).val / (r j).val)) := by
  have act : ∀ l, active 6 l := by decide +kernel
  have na : ¬ paired 6 := by decide
  simp [H,h,act i,act j,na,apply_ite val,mu_val,nu_val,inv_val (r_unit j),div_eq_mul_inv,
    eval_diag,eval_f]

end Coef
end CatLib.WZW.ExceptionalFour
