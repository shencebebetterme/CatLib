/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:08:34 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Arithmetic
public import CatLib.Models.WZW.ExceptionalFour.Annulus

/-! # Coordinates of the phases, dimensions and inverse factors in the crossing -/

@[expose] public section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Coef

def root : ℕ → Coef
  | 0 => real 1 0 0 0
  | 1 => make ⟨0,1,0,1⟩ ⟨0,-1,0,1⟩ 3
  | 2 => make ⟨0,0,1,0⟩ ⟨1,0,0,0⟩ 1
  | 3 => make ⟨0,1,0,0⟩ ⟨0,1,0,0⟩ 1
  | 4 => make ⟨1,0,0,0⟩ ⟨0,0,1,0⟩ 1
  | 5 => make ⟨0,-1,0,1⟩ ⟨0,1,0,1⟩ 3
  | 6 => make ⟨0,0,0,0⟩ ⟨1,0,0,0⟩ 0
  | 7 => make ⟨0,1,0,-1⟩ ⟨0,1,0,1⟩ 3
  | 8 => make ⟨-1,0,0,0⟩ ⟨0,0,1,0⟩ 1
  | 9 => make ⟨0,-1,0,0⟩ ⟨0,1,0,0⟩ 1
  | 10 => make ⟨0,0,-1,0⟩ ⟨1,0,0,0⟩ 1
  | 11 => make ⟨0,-1,0,-1⟩ ⟨0,-1,0,1⟩ 3
  | 12 => real (-1) 0 0 0
  | 13 => make ⟨0,-1,0,-1⟩ ⟨0,1,0,-1⟩ 3
  | 14 => make ⟨0,0,-1,0⟩ ⟨-1,0,0,0⟩ 1
  | 15 => make ⟨0,-1,0,0⟩ ⟨0,-1,0,0⟩ 1
  | 16 => make ⟨-1,0,0,0⟩ ⟨0,0,-1,0⟩ 1
  | 17 => make ⟨0,1,0,-1⟩ ⟨0,-1,0,-1⟩ 3
  | 18 => make ⟨0,0,0,0⟩ ⟨-1,0,0,0⟩ 0
  | 19 => make ⟨0,-1,0,1⟩ ⟨0,-1,0,-1⟩ 3
  | 20 => make ⟨1,0,0,0⟩ ⟨0,0,-1,0⟩ 1
  | 21 => make ⟨0,1,0,0⟩ ⟨0,-1,0,0⟩ 1
  | 22 => make ⟨0,0,1,0⟩ ⟨-1,0,0,0⟩ 1
  | 23 => make ⟨0,1,0,1⟩ ⟨0,1,0,-1⟩ 3
  | _ => 0

/-- Inverse of one minus the indicated nonidentity root of unity. -/
def resolvent : ℕ → Coef
  | 0 => real 0 0 0 0
  | 1 => make ⟨1,0,0,0⟩ ⟨2,1,1,1⟩ 1
  | 2 => make ⟨1,0,0,0⟩ ⟨2,0,1,0⟩ 1
  | 3 => make ⟨1,0,0,0⟩ ⟨1,1,0,0⟩ 1
  | 4 => make ⟨1,0,0,0⟩ ⟨0,0,1,0⟩ 1
  | 5 => make ⟨1,0,0,0⟩ ⟨2,-1,-1,1⟩ 1
  | 6 => make ⟨1,0,0,0⟩ ⟨1,0,0,0⟩ 1
  | 7 => make ⟨1,0,0,0⟩ ⟨-2,-1,1,1⟩ 1
  | 8 => make ⟨3,0,0,0⟩ ⟨0,0,1,0⟩ 5
  | 9 => make ⟨1,0,0,0⟩ ⟨-1,1,0,0⟩ 1
  | 10 => make ⟨1,0,0,0⟩ ⟨2,0,-1,0⟩ 1
  | 11 => make ⟨1,0,0,0⟩ ⟨-2,1,-1,1⟩ 1
  | 12 => real 1 0 0 0 2
  | 13 => make ⟨1,0,0,0⟩ ⟨2,-1,1,-1⟩ 1
  | 14 => make ⟨1,0,0,0⟩ ⟨-2,0,1,0⟩ 1
  | 15 => make ⟨1,0,0,0⟩ ⟨1,-1,0,0⟩ 1
  | 16 => make ⟨3,0,0,0⟩ ⟨0,0,-1,0⟩ 5
  | 17 => make ⟨1,0,0,0⟩ ⟨2,1,-1,-1⟩ 1
  | 18 => make ⟨1,0,0,0⟩ ⟨-1,0,0,0⟩ 1
  | 19 => make ⟨1,0,0,0⟩ ⟨-2,1,1,-1⟩ 1
  | 20 => make ⟨1,0,0,0⟩ ⟨0,0,-1,0⟩ 1
  | 21 => make ⟨1,0,0,0⟩ ⟨-1,-1,0,0⟩ 1
  | 22 => make ⟨1,0,0,0⟩ ⟨-2,0,-1,0⟩ 1
  | 23 => make ⟨1,0,0,0⟩ ⟨-2,-1,-1,-1⟩ 1
  | _ => 0

theorem root_one : (root 1).val = q^2 := by
  have p : q^2 = Complex.exp (((Real.pi/4 - Real.pi/6 : ℝ) : ℂ) * Complex.I) := by
    rw [q, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [p,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  simp only [root,make,val,Quad.val]
  push_cast
  ring

theorem root_val (n : ℕ) : (root (n%24)).val = q^(2*n) := by
  have step : ∀ i : Fin 24, (root ((i.val+1)%24) - root i.val * root 1).vanishes = true := by
    decide +kernel
  induction n with
  | zero => rw [Nat.mul_zero,pow_zero]; exact one
  | succ n ih =>
    have h := eq (step ⟨n%24, Nat.mod_lt _ (by decide)⟩)
    change (root ((n%24+1)%24)).val = (root (n%24) * root 1).val at h
    rw [Nat.mod_add_mod, mul, ih,root_one] at h
    rw [Nat.mul_succ, pow_add]
    exact h

theorem resolvent_val (n : ℕ) :
    (resolvent (n%24)).val = (1-q^(2*n))⁻¹ := by
  have check : ∀ i : Fin 24, i.val ≠ 0 →
      (resolvent i.val * (1-root i.val) - 1).vanishes = true := by decide +kernel
  rw [← root_val]
  by_cases h : n%24 = 0
  · rw [h]
    change (0 : Coef).val = (1 - (1 : Coef).val)⁻¹
    simp
  have hi := eq (check ⟨n%24,Nat.mod_lt _ (by decide)⟩ h)
  simp only [mul,sub,one] at hi
  exact eq_inv_of_mul_eq_one_left hi

def phase (i : Target) : ℕ := ![3,9,17,3,15,15,0,11,9] i
def ratio (a : Target) (i j : Path) : ℕ :=
  phase (pathTarget i) + phase (pathTarget j) + (24 - phase a)
def m (a : Target) (i j : Path) := root (ratio a i j % 24)
def f (a : Target) (i j : Path) := resolvent ((1+ratio a i j) % 24)
def mdim : Target → Coef :=
  ![real 1 0 0 0,real 2 0 0 1,real 4 0 0 2,real 5 0 0 2,real 3 0 0 1,
    real 3 0 0 1,real 6 0 0 2,real 4 0 0 2,real 2 0 0 1]

theorem mdim_val (i : Target) : (mdim i).val = D i := by
  have hy : (y : ℂ) = Real.sqrt 2 * (Real.sqrt 3 : ℂ) := by
    rw [y, ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [D, dim_eq]
  have tab : ∀ a : Target, coeff (target a) =
      (![(1,0),(2,1),(4,2),(5,2),(3,1),(3,1),(6,2),(4,2),(2,1)] a : ℕ × ℕ) := by decide +kernel
  rw [tab]
  fin_cases i <;> norm_num [mdim,real,make,val,Quad.val,pairVal,hy, show Quad.a 0 = 0 by rfl,
    show Quad.b 0 = 0 by rfl, show Quad.c 0 = 0 by rfl, show Quad.d 0 = 0 by rfl] <;> ring

theorem u_val (a : Target) : q^(2*phase a) = u a := by
  rw [u,eq_div_iff (by rw [twist_pow]; exact pow_ne_zero _ (q_prim.ne_zero (by decide))),
    twist_pow,twist_pow,← pow_add,qmod,qmod (exponent (target a))]
  congr 1
  exact (show ∀ i : Target, (2*phase i + exponent rho)%48 = exponent (target i)%48 by decide +kernel) a

theorem m_val (a : Target) (i j : Path) : (m a i j).val = b i * b j / u a := by
  have bp (k : Path) : q^(2*phase (pathTarget k)) = b k := u_val _
  rw [m,root_val,← bp,← bp,← u_val,eq_div_iff (pow_ne_zero _ (q_prim.ne_zero (by decide))),
    ← pow_add,← pow_add,qmod,qmod (2*phase (pathTarget i)+_)]
  have bound : phase a ≤ 24 := (show ∀ i : Target, phase i ≤ 24 by decide +kernel) a
  unfold ratio
  congr 1
  omega

theorem f_val (a : Target) (i j : Path) :
    (f a i j).val = (1-q^2 * (b i*b j/u a))⁻¹ := by
  rw [f,resolvent_val,Nat.mul_add,Nat.mul_one,pow_add, ← m_val,m,root_val]

def total : {n : ℕ} → (Fin n → Coef) → Coef
  | 0,_ => 0
  | n+1,g => g 0 + total (n := n) fun i => g i.succ

@[simp] theorem total_val {n : ℕ} (g : Fin n → Coef) :
    (total g).val = ∑ i, (g i).val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,add,ih,Fin.sum_univ_succ]

def recipro (x : Coef) : Coef :=
  let a := x.re*x.re + x.im*x.im
  let n := (a * a.adj).a
  let w := a.adj.scale (x.den * n.sign)
  make (x.re * w) (-(x.im * w)) (n.natAbs - 1)

def unit (x : Coef) := (x * x.recipro - 1).vanishes

theorem inv_val {x : Coef} (h : unit x = true) : x.recipro.val = x.val⁻¹ := by
  have hh := eq h
  rw [one,mul] at hh
  exact eq_inv_of_mul_eq_one_right hh

theorem ne {x : Coef} (h : unit x = true) : x.val ≠ 0 := by
  have hh := eq h
  rw [one,mul] at hh
  exact left_ne_zero_of_mul_eq_one hh

end Coef
end CatLib.WZW.ExceptionalFour
