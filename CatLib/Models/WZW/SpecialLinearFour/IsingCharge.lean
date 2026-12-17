/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:28:44 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.IsingDimension
public import CatLib.Models.WZW.SpecialLinearFour.Phases
public import CatLib.Models.WZW.SymplecticFour.Charge
public import CatLib.Models.Ising.Witt

/-! # The type A₃, level four Gauss sum

Simple-current rotations cancel opposite twist phases. The only surviving
exponents modulo 64 are 20, 36 and 60. Their contribution gives the
primitive Ising phase of exponent 15.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

theorem q_four : q ^ 4 = Ising.ζ := by
  rw [q, Ising.ζ, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem q_sixty : q ^ 60 = Ising.ζ ^ 15 := by
  rw [← q_four, ← pow_mul]

private def perm (a : Label) : Label :=
  if boxes a % 2 = 1 then rotate (rotate a)
  else if boxes a % 4 = 0 then rotate a else a

private def residue (a : Label) : ℕ := exponent a % 64

private theorem perm_spec : ∀ a : Label, perm (perm (perm (perm a))) = a ∧
    dimPair (perm a) = dimPair a ∧
    (residue (perm a) = (residue a + 32) % 64 ∧
      residue a ≠ 20 ∧ residue a ≠ 36 ∧ residue a ≠ 60 ∨
     perm a = a ∧ (residue a = 20 ∧ dimPair a = (6,4) ∨
       residue a = 36 ∧ dimPair a = (6,4) ∨ residue a = 60 ∧ dimPair a = (48,32))) := by
  decide +kernel

private def rotation : Label ≃ Label where
  toFun := perm
  invFun a := perm (perm (perm a))
  left_inv a := (perm_spec a).1
  right_inv a := (perm_spec a).1

private def term (a : Label) : ℂ :=
  q ^ residue a * (pairVal (dimPair a) : ℂ)

private def rest (a : Label) : ℂ :=
  (if residue a = 20 then q ^ 20 * (6 + 4 * y) else 0) +
  (if residue a = 36 then q ^ 36 * (6 + 4 * y) else 0) +
  (if residue a = 60 then q ^ 60 * (48 + 32 * y) else 0)

private theorem cancel_pair (a : Label) : term a + term (rotation a) = 2 * rest a := by
  obtain ⟨_,dim,h⟩ := perm_spec a
  change term a + term (perm a) = _
  unfold term rest
  rw [dim]
  rcases h with ⟨h,u,v,w⟩ | ⟨e,h⟩
  · rw [h, ← qmod, pow_add,q32, ite_eq_right u, ite_eq_right v, ite_eq_right w]
    ring
  · rw [e]
    rcases h with h|h|h <;> rw [h.1,h.2] <;> norm_num [pairVal] <;> ring

private theorem sum_pair : ∑ a : Label, term a =
    4 * (q ^ 20 + q ^ 36) * (6 + 4 * y) + q ^ 60 * (48 + 32 * y) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => cancel_pair a)
  rw [Finset.sum_add_distrib, rotation.sum_comp, ← Finset.mul_sum] at h
  have e : ∑ a : Label, term a = ∑ a : Label, rest a := by linear_combination h / 2
  rw [e]
  have a : (Finset.univ.filter fun i : Label => residue i = 20).card = 4 := by decide +kernel
  have b : (Finset.univ.filter fun i : Label => residue i = 36).card = 4 := by decide +kernel
  have c : (Finset.univ.filter fun i : Label => residue i = 60).card = 1 := by decide +kernel
  simp only [rest, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, a,b,c]
  push_cast
  ring

private theorem phases : q ^ 20 + q ^ 36 = -q ^ 60 * y := by
  have h : (y : ℂ) = q ^ 8 - q ^ 24 := by
    rw [y, ← Ising.dimension_spin, Ising.spin_root, ← q_four, ← pow_mul, ← pow_mul]
  rw [h, neg_mul, mul_sub, ← pow_add, ← pow_add, qmod (60+8), qmod (60+24)]
  change q ^ 20 + q ^ 36 = -(q ^ 4 - q ^ 20)
  rw [show 36 = 4 + 32 from rfl,pow_add,q32]
  ring

theorem S_gauss [Fintype (SimpleClass S)] :
    ribbonGaussSum R = Ising.ζ ^ 15 * (16 + 8 * y) := by
  have eq : ribbonGaussSum R = ∑ a : Label, term a := by
    rw [ribbonGaussSum, ← Equiv.sum_comp labels]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [S_positive, (quantumModel typeA 4).twistScalar_eq]
    change a.twist * (dim a : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, dim_sq, twist_pow, qmod]
    rfl
  rw [eq,sum_pair,phases,q_sixty]
  have hy : (y : ℂ) ^ 2 = 2 := by exact_mod_cast y_sq
  linear_combination -16 * Ising.ζ ^ 15 * hy

theorem S_charge [Fintype (SimpleClass S)] :
    multiplicativeCentralCharge R = Ising.ζ ^ 15 := by
  have pos : 0 < 16 + 8 * y := by have := y_pos; positivity
  rw [multiplicativeCentralCharge,S_gauss]
  have h : (16:ℂ) + 8 * y = ((16 + 8 * y : ℝ) : ℂ) := by push_cast; rfl
  rw [h,norm_mul,norm_pow,Ising.ζ_primitive.norm'_eq_one (by decide),one_pow,one_mul,
    Complex.norm_real,Real.norm_of_nonneg pos.le,mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr pos.ne')]

end CatLib.WZW.SpecialLinearFour
