/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:20:45 +08:00
-/
module

public import CatLib.Classification.RankFour.RTwoSpectrum

/-! # Forced low restriction rows and the residual Gram matrix of R₂ -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RTwo
open scoped Classical Matrix

private def gramMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![4,5,6,7],![5,29,31,36],![6,31,40,43],![7,36,43,53]]

private def lowMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1,0,0,0],![1,2,2,2],![1,1,3,2],![1,2,1,3]]

private theorem shape (s t u : ℤ) (sp : 0≤s) (tp : 0≤t) (up : 0≤u)
    (smax : s≤3) (tmax : t≤2) (umax : u≤2) (sum : s+t+u=5)
    (lb : (6*s-12)^2+(6*t-9)^2+(6*u-9)^2≤18) :
    s=2 ∧ ((t=1 ∧ u=2) ∨ (t=2 ∧ u=1)) := by
  interval_cases s <;> interval_cases t <;> interval_cases u <;> norm_num at *

private theorem progression_norm {I : Type*} (S : Finset I) (z : I → Fin 4 → ℤ) :
    let q (i j : Fin 4) := ∑ b∈S,z b i*z b j
    (∑ b∈S,(z b 1-2*z b 2+z b 3)^2)=
      q 1 1-4*q 1 2+2*q 1 3+4*q 2 2-4*q 2 3+q 3 3 := by
  intro q
  simp only [q,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The four forced constituents exhaust the norm of the second difference
of the three nonunit restriction coefficients. Each remaining row is an
arithmetic progression. Its middle entry and step have Gram entries 26, 4, 2. -/
theorem induction_rows {I : Type*} [Fintype I] [DecidableEq I] (U : Finset I)
    (B : Fin 4 ≃ ↥U) (c : I → Fin 4 → ℕ)
    (unit : ∀ b,c b 0=if b∈U then 1 else 0)
    (dim : ∀ j,∑ i,(c (B j).1 i:ℝ)*values i=sizes j)
    (gram : ∀ i j,∑ b,c b i*c b j=∑ l,∑ k,table i l k*table l j k) :
    (∑ j : Fin 4,(c (B j).1 1:ℝ)*sizes j)=8+30*δ ∧
    (∑ j : Fin 4,(c (B j).1 3:ℝ)*sizes j)=12+42*δ ∧
    (∀ b∈Uᶜ,(c b 1:ℤ)+(c b 3:ℤ)=2*(c b 2:ℤ)) ∧
    (∑ b∈Uᶜ,(c b 2:ℤ)^2)=26 ∧
    (∑ b∈Uᶜ,(c b 2:ℤ)*((c b 3:ℤ)-c b 2))=4 ∧
    (∑ b∈Uᶜ,((c b 3:ℤ)-c b 2)^2)=2 := by
  let z (b : I) (i : Fin 4) : ℤ := c b i
  let L (j i : Fin 4) := z (B j).1 i
  let w (b : I) := z b 1-2*z b 2+z b 3
  have g (i j) : (∑ b,z b i*z b j)=gramMatrix i j := by
    have val : ((∑ l,∑ k,table i l k*table l j k : ℕ):ℤ)=gramMatrix i j := by
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [←val]
    dsimp only [z]
    exact_mod_cast gram i j
  have sumU {A : Type} [AddCommMonoid A] (f : I → A) :
      (∑ b∈U,f b)=∑ j,f (B j).1 := by
    rw [Finset.sum_subtype U (fun _ => Iff.rfl),←B.sum_comp]
  have u0 (j) : L j 0=1 := by simp [L,z,unit,(B j).2]
  have col (i) : (∑ j,L j i)=gramMatrix 0 i := by
    have h := g 0 i
    have check (b) : z b 0*z b i=if b∈U then z b i else 0 := by
      dsimp [z];rw [unit];split_ifs <;> simp
    simp only [check,←Finset.sum_filter,show Finset.univ.filter (· ∈ U)=U by ext;simp] at h
    rwa [sumU] at h
  have coord (j) : 1-L j 1+L j 3=(![1,1,2,2] : Fin 4 → ℤ) j ∧
      L j 1+L j 2+L j 3=(![0,6,6,6] : Fin 4 → ℤ) j := by
    apply compare
    have h := dim j
    have unit' : c (B j).1 0=1 := by simp [unit,(B j).2]
    simp only [Fin.sum_univ_four,values,Matrix.cons_val,unit',Nat.cast_one,mul_one] at h
    fin_cases j <;> simp [sizes,Matrix.cons_val] at h ⊢ <;> dsimp [L,z] <;> push_cast <;> linarith only [h]
  have p0 := coord 0
  have p1 := coord 1
  have p2 := coord 2
  have p3 := coord 3
  norm_num [Matrix.cons_val] at p0 p1 p2 p3
  have non (j i) : 0≤L j i := by exact Nat.cast_nonneg _
  have s0 : L 0 1=0 := by linarith [non 0 1,non 0 2,non 0 3,p0.2]
  have t0 : L 0 2=0 := by linarith [non 0 2,non 0 3,p0.2]
  have u0' : L 0 3=0 := by omega
  have cs := col 1
  norm_num [gramMatrix,Fin.sum_univ_four,Matrix.cons_val,s0] at cs
  have big : ∑ b,w b^2=18 := by
    rw [show (∑ b,w b^2)=_ from progression_norm Finset.univ z]
    norm_num [g,gramMatrix,Matrix.cons_val]
  have cut := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun b => w b^2) (Finset.subset_univ U)
    (fun b _ _ => sq_nonneg _)
  rw [big,sumU,Fin.sum_univ_four] at cut
  change (L 0 1-2*L 0 2+L 0 3)^2+(L 1 1-2*L 1 2+L 1 3)^2+
    (L 2 1-2*L 2 2+L 2 3)^2+(L 3 1-2*L 3 2+L 3 3)^2≤18 at cut
  have q1 : L 1 1-2*L 1 2+L 1 3=6*L 1 1-12 := by omega
  have q2 : L 2 1-2*L 2 2+L 2 3=6*L 2 1-9 := by omega
  have q3 : L 3 1-2*L 3 2+L 3 3=6*L 3 1-9 := by omega
  rw [s0,t0,u0',q1,q2,q3] at cut
  norm_num at cut
  obtain ⟨x,swap⟩ := shape (L 1 1) (L 2 1) (L 3 1) (non ..) (non ..) (non ..)
    (by linarith [(non 1 2),p1.1,p1.2]) (by have := non 2 2;omega) (by have := non 3 2;omega) cs cut
  have form : L=lowMatrix ∨ L=fun i => lowMatrix (Equiv.swap 2 3 i) := by
    rcases swap with ⟨v,b⟩|⟨v,b⟩
    · left;funext j i;fin_cases j <;> fin_cases i <;> simp [lowMatrix,Matrix.cons_val,u0] <;> omega
    · right;funext j i;fin_cases j <;> fin_cases i <;> norm_num [lowMatrix,Matrix.cons_val,Equiv.swap_apply_def,u0] <;> omega
  let Q (i j : Fin 4) := ∑ b∈Uᶜ,z b i*z b j
  have sub (i j) : (∑ a,L a i*L a j)+Q i j=gramMatrix i j := by
    have h := U.sum_add_sum_compl (fun b => z b i*z b j)
    rwa [sumU,g] at h
  have sumL : ∀ i j,(∑ a,L a i*L a j)=∑ a,lowMatrix a i*lowMatrix a j := by
    intro i j
    rcases form with hh|hh
    · rw [hh]
    · rw [hh]
      exact Equiv.sum_comp (Equiv.swap 2 3) (fun a => lowMatrix a i*lowMatrix a j)
  have Z (i j) := sub i j
  simp only [sumL] at Z
  have a11 := Z 1 1
  have a12 := Z 1 2
  have a13 := Z 1 3
  have a22 := Z 2 2
  have a23 := Z 2 3
  have a33 := Z 3 3
  norm_num [Fin.sum_univ_four,lowMatrix,gramMatrix,Matrix.cons_val] at a11 a12 a13 a22 a23 a33
  have high : ∑ b∈Uᶜ,w b^2=0 := by
    have h := progression_norm Uᶜ z
    change (∑ b∈Uᶜ,w b^2)=Q 1 1-4*Q 1 2+2*Q 1 3+4*Q 2 2-4*Q 2 3+Q 3 3 at h
    omega
  have middle : (∑ b∈Uᶜ,z b 2^2)=26 := by simpa only [pow_two] using (show Q 2 2=26 by omega)
  have step : (∑ b∈Uᶜ,z b 2*(z b 3-z b 2))=4 := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    change Q 2 3-Q 2 2=4
    omega
  have step2 : (∑ b∈Uᶜ,(z b 3-z b 2)^2)=2 := by
    have h : (∑ b∈Uᶜ,(z b 3-z b 2)^2)=Q 3 3-2*Q 2 3+Q 2 2 := by
      simp only [Q,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    omega
  refine ⟨?_,?_,?_,middle,step,step2⟩
  · change (∑ j,(L j 1:ℝ)*sizes j)=_
    rcases form with hh|hh <;> rw [hh] <;>
      norm_num [Fin.sum_univ_four,lowMatrix,sizes,Equiv.swap_apply_def,Matrix.cons_val] <;> ring
  · change (∑ j,(L j 3:ℝ)*sizes j)=_
    rcases form with hh|hh <;> rw [hh] <;>
      norm_num [Fin.sum_univ_four,lowMatrix,sizes,Equiv.swap_apply_def,Matrix.cons_val] <;> ring
  · intro b hb
    have w0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (w b))).mp high b hb
    have h : w b=0 := sq_eq_zero_iff.mp w0
    change z b 1+z b 3=2*z b 2
    dsimp [w] at h
    omega

end CatLib.RankFour.RTwo
