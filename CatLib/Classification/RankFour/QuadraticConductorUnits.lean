/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticConductorProfiles

/-! # Unit gaps in the quadratic conductor estimates of §3.4

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.QuadraticConductor

/-- On a quadratic integer with doubled coordinates (a,b), the positive
functional in §3.4 is (a−cVb/(U+2))/2. Its strict bounds give this
inequality after clearing denominators. -/
def ShortFunctional (c U V : ℕ) : Prop :=
  ∃ a b : ℤ, a%2=(b*c)%2 ∧
    0 < a*((U:ℤ)+2)-c*V*b ∧ a*((U:ℤ)+2)-c*V*b < 2*((U:ℤ)+2)

/-- Express the functional on the conjugate pair of a quadratic integer
in doubled coordinates. Its values between zero and one give precisely
the strict integer inequalities used to exclude the least unit. -/
theorem shortFunctional_of_trace {c U V : ℕ} {a b : ℤ}
    (parity : a%2=(b*c)%2) (pell : U^2=4+c*V^2)
    (u ξ ξ' : ℝ)
    (unit : 2*u=U+V*Real.sqrt c)
    (coord : 2*ξ=a+b*Real.sqrt c) (conjugate : 2*ξ'=a-b*Real.sqrt c)
    (positive : 0<(ξ+u*ξ')/(1+u)) (small : (ξ+u*ξ')/(1+u)<1) :
    ShortFunctional c U V := by
  let s := Real.sqrt c
  have pn : (U:ℝ)^2=4+c*V^2 := by exact_mod_cast pell
  have sq : s^2=c := Real.sq_sqrt (Nat.cast_nonneg _)
  have uv : 0≤u := by linarith only [unit,show 0≤(V:ℝ)*Real.sqrt c by positivity,Nat.cast_nonneg (α:=ℝ) U]
  have den : 0<1+u := by linarith
  have factor : 2*((U:ℝ)+2)*((ξ+u*ξ')/(1+u))=
      (a:ℝ)*(U+2)-c*V*b := by
    have v : u=(U+V*s)/2 := by linarith only [unit]
    have x : ξ=(a+b*s)/2 := by linarith only [coord]
    have x' : ξ'=(a-b*s)/2 := by linarith only [conjugate]
    field_simp [den.ne']
    rw [v,x,x']
    linear_combination -(b:ℝ)*s/2*pn -
      ((b:ℝ)*V/2)*((U:ℝ)+2)*sq
  refine ⟨a,b,parity,?_,?_⟩
  · exact_mod_cast (factor ▸ mul_pos (by positivity : 0<2*((U:ℝ)+2)) positive)
  · have le := mul_lt_mul_of_pos_left small (show 0<2*((U:ℝ)+2) by positivity)
    rw [factor,mul_one] at le
    exact_mod_cast le

/-- The strict interval excludes each least positive unit by parity.
The Pell equation then gives the four lower bounds on the weight λ
used in the Cauchy–Schwarz step. -/
theorem unit_weights {c U V : ℕ} (trace : 3≤U) (positive : 0<V)
    (pell : U^2=4+c*V^2) (short : ShortFunctional c U V) :
    let l := ((U:ℝ)-2)/(U+2)
    1/5≤l ∧ (c=5 → 5/9≤l) ∧ (c=8 → 8/9≤l) ∧ (c=12 → 3/4≤l) ∧
    (24≤c → 1/2≤l) := by
  have lower (q : ℝ) (n : ℕ) (un : n≤U) (small : q≤1)
      (test : q*((n:ℝ)+2)≤n-2) : q≤((U:ℝ)-2)/(U+2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have le : (n:ℝ)≤U := by exact_mod_cast un
    nlinarith only [test,sub_nonneg.mpr le,mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr le)]
  obtain ⟨a,b,parity,lo,hi⟩ := short
  have csmall (bound : ℕ) (ub : U<bound) (cp : 0<c) : V<bound := by
    by_contra! bad
    nlinarith only [pell,Nat.mul_self_le_mul_self (show U≤V by omega),
      Nat.mul_le_mul_right (V^2) (show 1≤c by omega)]
  refine ⟨lower _ 3 trace (by norm_num) (by norm_num),?_,?_,?_,?_⟩
  · rintro rfl
    apply lower _ 7 _ (by norm_num) (by norm_num)
    by_contra! bad
    have v := csmall 7 bad (by decide)
    have check : ∀ u v : Fin 7, 3≤(u:ℕ) → 0<(v:ℕ) →
          (u:ℕ)^2=4+5*(v:ℕ)^2 → (u:ℕ)=3 ∧ (v:ℕ)=1 := by decide +kernel
    obtain ⟨rfl,rfl⟩ := check ⟨U,bad⟩ ⟨V,v⟩ trace positive pell
    norm_num at parity lo hi
    omega
  · rintro rfl
    apply lower _ 34 _ (by norm_num) (by norm_num)
    by_contra! bad
    have v : V<12 := by by_contra! t; nlinarith only [pell,
      Nat.mul_self_le_mul_self (show U≤33 by omega),Nat.mul_self_le_mul_self t]
    have exception : U=6 ∧ V=2 := by
      have check : ∀ u : Fin 34, ∀ v : Fin 12, 3≤(u:ℕ) → 0<(v:ℕ) →
          (u:ℕ)^2=4+8*(v:ℕ)^2 → (u:ℕ)=6 ∧ (v:ℕ)=2 := by decide +kernel
      exact check ⟨U,bad⟩ ⟨V,v⟩ trace positive pell
    rcases exception with ⟨rfl,rfl⟩
    norm_num at parity lo hi
    omega
  · rintro rfl
    apply lower _ 14 _ (by norm_num) (by norm_num)
    by_contra! bad
    have v := csmall 14 bad (by decide)
    have check : ∀ u v : Fin 14, 3≤(u:ℕ) → 0<(v:ℕ) →
          (u:ℕ)^2=4+12*(v:ℕ)^2 → (u:ℕ)=4 ∧ (v:ℕ)=1 := by decide +kernel
    obtain ⟨rfl,rfl⟩ := check ⟨U,bad⟩ ⟨V,v⟩ trace positive pell
    norm_num at parity lo hi
    omega
  · intro large
    apply lower _ 6 _ (by norm_num) (by norm_num)
    by_contra! bad
    nlinarith only [pell,Nat.mul_self_le_mul_self (show U≤5 by omega),
      Nat.mul_self_le_mul_self (show 1≤V by omega),
      Nat.mul_le_mul large (Nat.mul_self_le_mul_self (show 1≤V by omega))]

/-- Integral trace and positive integral norm of the dimension ratio force
its larger conjugate r to satisfy 2 r²≥13. -/
theorem conjugate_ratio_gap {x r : ℝ} {n : ℕ} {z : ℤ}
    (xp : 0<x) (small : x<1) (rp : 0<r) (np : 0<n)
    (trace : x+r=z) (norm : x*r=n) : 13≤2*r^2 := by
  have one : (1:ℝ)≤n := by exact_mod_cast np
  have rq : 1<r := by nlinarith only [one,norm,mul_pos (sub_pos.mpr small) rp]
  have zbig : 3≤z := by
    have two : (2:ℝ)<z := by
      nlinarith only [one,norm,trace,mul_pos (sub_pos.mpr small) (sub_pos.mpr rq)]
    have t : (2:ℤ)<z := by exact_mod_cast two
    omega
  by_cases three : z=3
  · subst z
    norm_num at trace
    have normone : n=1 := by
      by_contra! wrong
      have two : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
      have eq : r=3-x := by linarith only [trace]
      rw [eq] at norm
      nlinarith only [two,norm,mul_pos (sub_pos.mpr small) (show 0<2-x by linarith)]
    rw [normone,Nat.cast_one] at norm
    rw [show x=3-r by linarith only [trace]] at norm
    have low : 13/5<r := by
      by_contra! bad
      nlinarith only [norm,mul_nonneg (sub_nonneg.mpr bad) (show 0≤r+13/5-3 by linarith)]
    nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤13/5) low.le]
  · have big : (4:ℝ)≤z := by exact_mod_cast (show 4≤z by omega)
    nlinarith only [trace,small,big,mul_self_le_mul_self (by norm_num : (0:ℝ)≤3) (show 3≤r by linarith)]

end CatLib.RankFour.QuadraticConductor
