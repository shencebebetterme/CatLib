/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Sqrt

/-! # Quadratic discriminants and the exceptional Fibonacci dimension

Section 3.4 of Dong–Palcoux–Plessis, hexagon:2611.00645v2.
All inequalities in the profile enumeration use rational integers.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.QuadraticConductor

/-- The possible ranges of positive fundamental quadratic discriminants. -/
def DiscriminantRange (c : ℕ) : Prop :=
  c=5 ∨ c=8 ∨ c=12 ∨ (13≤c ∧ c%2=1) ∨ 24≤c

/-- The two conductor estimates (3.9) force the larger signed dimension
below nine. Here d is the reciprocal signed gap, D the ordinary gap, and
w the total signed complementary mass. -/
theorem signed_dimension_lt_nine {c : ℕ} {E d D w l : ℝ}
    (discs : DiscriminantRange c) (mass : d+w=1-2/E)
    (gap : 14*d^2≤2*D^2+d^2)
    (both : 2*D^2+d^2+l*w^2≤4/(c:ℝ))
    (signed : d^2+l*w^2≤(c.gcd 4:ℕ)/(c:ℝ))
    (universal : 1/5≤l) (five : c=5 → 5/9≤l) (eight : c=8 → 8/9≤l)
    (twelve : c=12 → 3/4≤l) (even : 24≤c → 1/2≤l) : E<9 := by
  have weighted (x y : ℝ) (nonneg : 0<y) (h : x/y≤l) :
      (x:ℝ)*w^2≤y*(l*w^2) := by
    have a := (div_le_iff₀ nonneg).mp h
    nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg w)]
  have total : (d+w)^2≤67/112 := by
    rcases discs with rfl|rfl|rfl|⟨large,odd⟩|large
    · norm_num at signed
      have wt := weighted 5 9 (by norm_num) (five rfl)
      nlinarith only [wt,signed,sq_nonneg (9*d-5*w)]
    · norm_num at both
      have wt := weighted 8 9 (by norm_num) (eight rfl)
      nlinarith only [wt,gap,both,sq_nonneg (126*d-8*w)]
    · norm_num at both
      have wt := weighted 3 4 (by norm_num) (twelve rfl)
      nlinarith only [wt,gap,both,sq_nonneg (56*d-3*w)]
    · have cop : c.gcd 4=1 := by
        have : c.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)
        simpa using this.pow_right 2
      have cb : (13:ℝ)≤c := by exact_mod_cast large
      rw [cop] at signed
      have small : d^2+l*w^2≤1/13 := signed.trans (by
        norm_cast
        exact one_div_le_one_div_of_le (by norm_num) cb)
      have wt := weighted 1 5 (by norm_num) universal
      nlinarith only [wt,small,sq_nonneg (5*d-w)]
    · have cb : (24:ℝ)≤c := by exact_mod_cast large
      have small : 2*D^2+d^2+l*w^2≤4/24 := both.trans (by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) cb)
      have wt := weighted 1 2 (by norm_num) (even large)
      nlinarith only [wt,small,gap,sq_nonneg (28*d-w)]
  by_contra! h
  have low : 7/9≤d+w := by
    rw [mass]
    have two := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<9) h
    linarith
  nlinarith only [total,mul_self_le_mul_self (by norm_num : 0≤(7/9:ℝ)) low]

/-- Entries (c,a,b,n) stand for a signed dimension (a+b√c)/2 with norm n. -/
def dimensionRows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5,5,1,5),(5,10,0,25),(5,10,2,20),(8,8,0,16),(8,8,2,8),(8,16,0,64),(12,12,0,36)]

private def discriminants : List ℕ := [5,8,12,13,15,17]

private def dimensionTest (c a b : ℕ) : Bool :=
  let n := (a^2-c*b^2)/4
  decide (c∣a ∧ a%2=(b*c)%2 ∧ 2<a ∧ c*b^2<(a-2)^2 ∧ c*b^2<(18-a)^2 ∧
    0<n ∧ a^2=4*n+c*b^2 ∧ n∣a^2)

private theorem dimension_check : discriminants.all (fun c => (List.range 18).all (fun a =>
    (List.range 18).all (fun b => !dimensionTest c a b ||
      decide ((c,a,b,(a^2-c*b^2)/4) ∈ dimensionRows))))=true := by decide +kernel

/-- The d-number divisibility and the bounds 1<E'≤E<9 leave exactly the
seven candidates in the first integer enumeration of §3.4. -/
theorem seven_dimensions {c a b n : ℕ} (disc : DiscriminantRange c) (dvd : c∣a)
    (trace : 2<a ∧ a<18) (parity : a%2=(b*c)%2) (conj : c*b^2<(a-2)^2)
    (bound : c*b^2<(18-a)^2) (pos : 0<n) (norm : a^2=4*n+c*b^2) (dn : n∣a^2) :
    (c,a,b,n) ∈ dimensionRows := by
  have ca := Nat.le_of_dvd (by omega : 0<a) dvd
  have cm : c∈discriminants := by
    simp only [discriminants,List.mem_cons]
    rcases disc with h|h|h|h|h <;> omega
  have cp : 1≤c := by
    simp [discriminants] at cm
    omega
  have ab : a-2<18 := by omega
  have bb : b<18 := by
    by_contra! bad
    nlinarith only [conj,Nat.mul_self_le_mul_self (show 18≤b from bad),
      Nat.mul_self_le_mul_self (show a-2≤17 by omega),
      Nat.mul_le_mul_right (b^2) cp]
  have extract : (a^2-c*b^2)/4=n := by rw [norm,Nat.add_sub_cancel]; omega
  have test : dimensionTest c a b=true := by
    simpa [dimensionTest,extract] using And.intro dvd ⟨parity,trace.1,conj,bound,pos,norm,dn⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp dimension_check c cm) a
    (List.mem_range.mpr trace.2)) b (List.mem_range.mpr bb)
  simpa only [test,Bool.not_true,Bool.false_or,decide_eq_true_eq,extract] using h

/-- The signed complementary trace h and discriminant coefficient j are
determined by its norm m, the reciprocal sum, and conjugacy. -/
def signedRows : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [((5,10,0,25),(15,5,25)),((5,10,2,20),(10,2,20)),
   ((8,16,0,64),(48,16,64)),((12,12,0,36),(24,6,36))]

private theorem signed_check : dimensionRows.all (fun dim =>
    (List.range (dim.2.2.2+1)).all (fun m =>
    let (c,a,_,n) := dim
    let h := m*(n-a)/n
    (List.range h).all (fun j => !decide (m∣n ∧ 0<j ∧ n*h=m*(n-a) ∧ h^2=4*m+c*j^2) ||
      decide ((dim,(h,j,m))∈signedRows))))=true := by decide +kernel

/-- Precisely the four signed profiles printed in §3.4 survive the norm
divisibility, mass balance and positive discriminant checks. -/
theorem four_profiles {c a b n h j m : ℕ}
    (dim : (c,a,b,n)∈dimensionRows) (div : m∣n) (positive : 0<j ∧ 0<m)
    (mass : n*h=m*(n-a)) (norm : h^2=4*m+c*j^2) :
    ((c,a,b,n),(h,j,m))∈signedRows := by
  have pos : 0<n ∧ 1≤c := by
    simp [dimensionRows] at dim
    rcases dim with q|q|q|q|q|q|q <;> omega
  have small : j<h := by
    by_contra! bad
    nlinarith only [norm,Nat.mul_self_le_mul_self bad,Nat.mul_le_mul_right (j^2) pos.2,positive.2]
  have extract : m*(n-a)/n=h := by rw [←mass,Nat.mul_div_cancel_left _ pos.1]
  have A := List.all_eq_true.mp (List.all_eq_true.mp signed_check (c,a,b,n) dim) m
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos.1 div)))
  dsimp only at A
  rw [extract] at A
  have ans := List.all_eq_true.mp A j (List.mem_range.mpr small)
  simpa [div,positive.1,mass,norm] using ans

private theorem ordinary_check : [20,25].all (fun n => (List.range (n+1)).all (fun l =>
    (List.range l).all (fun a => (List.range a).all (fun b =>
    !decide (l∣n ∧ 0<b ∧ 5∣a ∧ a^2=4*l+5*b^2) ||
      decide ((n,l,a,b)=(20,20,10,2) ∨ (n,l,a,b)=(25,25,15,5))))))=true := by
  decide +kernel

/-- The two norm-five-field profiles have just one possible ordinary
dimension each. At norm 20 it repeats the signed dimension. -/
theorem ordinary_profiles {n l a b : ℕ} (profile : n=20 ∨ n=25) (div : l∣n)
    (trace : a<l) (pos : 0<b) (five : 5∣a) (norm : a^2=4*l+5*b^2) :
    (n,l,a,b)=(20,20,10,2) ∨ (n,l,a,b)=(25,25,15,5) := by
  have hm : n∈[20,25] := by simpa using profile
  have lp := Nat.le_of_dvd (by omega : 0<n) div
  have bp : b<a := by by_contra! bad; nlinarith only [norm,pos,Nat.mul_self_le_mul_self bad,sq_pos_of_pos pos]
  have A := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ordinary_check n hm) l (List.mem_range.mpr (by omega))) a
    (List.mem_range.mpr trace)) b (List.mem_range.mpr bp)
  simpa [div,pos,five,norm] using A

end CatLib.RankFour.QuadraticConductor
