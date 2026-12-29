/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticFibonacciTables
public import CatLib.Classification.RankFour.QuadraticIntegerCoordinates

/-! # Orthogonality determines the three nonunit Fibonacci dimensions

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.QuadraticConductor
open CatLib CatLib.RankFour CategoryTheory IntermediateField
open scoped Classical goldenRatio

private def trCoord (x : Fin 7) : ℤ := (x.val:ℤ)-3
private def radCoord (x : Fin 3) : ℤ := (x.val:ℤ)-1

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem three_squares : ∀ i j k : Fin 7, ∀ r s t : Fin 3,
    trCoord i^2+trCoord j^2+trCoord k^2=11 →
    radCoord r^2+radCoord s^2+radCoord t^2=3 →
    trCoord i*radCoord r+trCoord j*radCoord s+trCoord k*radCoord t=5 →
    (0<trCoord i ∨ 0<radCoord r) → (0<trCoord j ∨ 0<radCoord s) →
    (0<trCoord k ∨ 0<radCoord t) →
    (radCoord r=1 ∧ radCoord s=1 ∧ radCoord t=1) ∧
    ((trCoord i=3 ∧ trCoord j=1 ∧ trCoord k=1) ∨
     (trCoord i=1 ∧ trCoord j=3 ∧ trCoord k=1) ∨
     (trCoord i=1 ∧ trCoord j=1 ∧ trCoord k=3)) := by decide +kernel

/-- The three nonunit trace coordinates have squares summing to eleven,
and the three radical coordinates have squares summing to three. Positivity
and their mixed sum select the positive signs. -/
private theorem permute_dimensions (a b : Fin 4 → ℤ) (x : Fin 4 → ℝ)
    (a0 : a 0=2) (b0 : b 0=0) (x0 : x 0=1) (pos : ∀ i,0<x i)
    (val : ∀ i,2*x i=a i+b i*Real.sqrt 5)
    (tr : ∑ i,a i^2=15) (rad : ∑ i,b i^2=3) (mixed : ∑ i,a i*b i=5) :
    ∃ p : Equiv.Perm (Fin 4), p 0=0 ∧ ∀ i,x (p i)=fibonacciDimensions i := by
  have ab i : -3≤a i ∧ a i≤3 := by
    have s : a i^2≤15 := tr ▸ Finset.single_le_sum (s:=Finset.univ) (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
    constructor <;> by_contra! h
    · have h' : a i≤ -4 := by omega
      nlinarith only [s,mul_nonneg_of_nonpos_of_nonpos (a:=(a i+4)) (b:=(a i-4)) (by omega) (by omega)]
    · have h' : 4≤a i := by omega
      nlinarith only [s,mul_nonneg (a:=(a i+4)) (b:=(a i-4)) (by omega) (by omega)]
  have bb i : -1≤b i ∧ b i≤1 := by
    have s : b i^2≤3 := rad ▸ Finset.single_le_sum (s:=Finset.univ) (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)
    constructor <;> by_contra! h
    · have h' : b i≤ -2 := by omega
      nlinarith only [s,mul_nonneg_of_nonpos_of_nonpos (a:=(b i+2)) (b:=(b i-2)) (by omega) (by omega)]
    · have h' : 2≤b i := by omega
      nlinarith only [s,mul_nonneg (a:=(b i+2)) (b:=(b i-2)) (by omega) (by omega)]
  let A (i) : Fin 7 := ⟨(a i+3).toNat,by have := ab i;omega⟩
  let B (i) : Fin 3 := ⟨(b i+1).toNat,by have := bb i;omega⟩
  have aa i : trCoord (A i)=a i := by dsimp [trCoord,A];have := ab i;omega
  have bc i : radCoord (B i)=b i := by dsimp [radCoord,B];have := bb i;omega
  have sign i : 0<a i ∨ 0<b i := by
    by_contra! both
    have an : (a i:ℝ)≤0 := by exact_mod_cast both.1
    have bn : (b i:ℝ)≤0 := by exact_mod_cast both.2
    linarith only [val i,pos i,an,mul_nonpos_of_nonpos_of_nonneg bn (Real.sqrt_nonneg 5)]
  have check := three_squares (A 1) (A 2) (A 3) (B 1) (B 2) (B 3)
  simp only [aa,bc] at check
  simp only [Fin.sum_univ_four,a0,b0] at tr rad mixed
  obtain ⟨⟨b1,b2,b3⟩,cases⟩ := check (by linarith only [tr]) (by linarith only [rad])
    (by linarith only [mixed]) (sign 1) (sign 2) (sign 3)
  have v1 := val 1
  have v2 := val 2
  have v3 := val 3
  rw [b1] at v1;rw [b2] at v2;rw [b3] at v3
  rcases cases with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · refine ⟨Equiv.swap 1 3,by decide,?_⟩
    intro i
    fin_cases i <;> norm_num [Equiv.swap_apply_def,fibonacciDimensions,fibonacciConstant,fibonacciPhi,Real.goldenRatio,Matrix.cons_val]
    all_goals norm_num [h1,h2,h3] at v1 v2 v3;linarith only [x0,v1,v2,v3]
  · refine ⟨Equiv.swap 2 3,by decide,?_⟩
    intro i
    fin_cases i <;> norm_num [Equiv.swap_apply_def,fibonacciDimensions,fibonacciConstant,fibonacciPhi,Real.goldenRatio,Matrix.cons_val]
    all_goals norm_num [h1,h2,h3] at v1 v2 v3;linarith only [x0,v1,v2,v3]
  · refine ⟨Equiv.refl _,rfl,?_⟩
    intro i
    fin_cases i <;> norm_num [fibonacciDimensions,fibonacciConstant,fibonacciPhi,Real.goldenRatio,Matrix.cons_val]
    all_goals norm_num [h1,h2,h3] at v1 v2 v3;linarith only [x0,v1,v2,v3]

/-- Two orthogonal conjugate rows with global dimension (15+5√5)/2
have simple dimensions 1,φ,φ,1+φ up to a permutation fixing the unit. -/
theorem fibonacci_dimensions_of_orthogonality {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {τ : ℂ ≃+* ℂ} (pair : ∀ x : K,((Algebra.trace ℚ K x:ℚ):ℂ)=(x:ℂ)+τ x ∧
      ((Algebra.norm ℚ x:ℚ):ℂ)=(x:ℂ)*τ x)
    (mem : (Real.sqrt 5:ℂ)∈K) (anti : τ (Real.sqrt 5:ℂ)= -(Real.sqrt 5:ℂ))
    (d : Fin 4 → ℝ) (pos : ∀ i,0<d i) (unit : d 0=1)
    (di : ∀ i,IsIntegral ℤ (d i:ℂ)) (dm : ∀ i,(d i:ℂ)∈K)
    (orth : ∑ i,(d i:ℂ)*τ (d i:ℂ)=0) (mass : ∑ i,d i^2=(15+5*Real.sqrt 5)/2) :
    ∃ p : Equiv.Perm (Fin 4), p 0=0 ∧ ∀ i,d (p i)=fibonacciDimensions i := by
  let r : ℂ := Real.sqrt 5
  have rs : r^2=5 := by dsimp [r];exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have rn : r≠0 := by dsimp [r];exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5)).ne'
  have squarefree : Squarefree (5:ℕ) := Irreducible.squarefree (show Nat.Prime 5 by decide)
  let z i := (integerCoordinates pair (m:=5) squarefree (by decide) (by simpa using mem)
    (by simpa using anti) (dm i) (di i)).some
  let a i := (z i).trace
  let b i := (z i).coeff
  have hs i : (a i:ℂ)=(d i:ℂ)+τ (d i:ℂ) := (z i).sum
  have hd i : (d i:ℂ)-τ (d i:ℂ)=(b i:ℂ)*r := by
    simpa [r,fundamentalDiscriminant,b] using (z i).difference
  have zeroA : a 0=2 := by
    have h := hs 0
    rw [unit,Complex.ofReal_one,map_one] at h
    exact_mod_cast h
  have zeroB : b 0=0 := by
    have h := hd 0
    rw [unit,Complex.ofReal_one,map_one,sub_self] at h
    exact_mod_cast (mul_eq_zero.mp h.symm).resolve_right rn
  have dt : ∑ i,(d i:ℂ)^2=(15+5*r)/2 := by dsimp [r];exact_mod_cast mass
  have dc := congrArg τ dt
  simp only [map_sum,map_pow,map_div₀,map_add,map_mul,map_ofNat] at dc
  change τ r= -r at anti
  rw [anti] at dc
  have tr i : (a i:ℂ)^2=(d i:ℂ)^2+(τ (d i:ℂ))^2+2*((d i:ℂ)*τ (d i:ℂ)) := by rw [hs];ring
  have rad i : 5*(b i:ℂ)^2=(d i:ℂ)^2+(τ (d i:ℂ))^2-2*((d i:ℂ)*τ (d i:ℂ)) := by
    have h := congrArg (·^2) (hd i)
    rw [mul_pow,rs] at h
    linear_combination -h
  have mix i : (a i:ℂ)*(b i:ℂ)*r=(d i:ℂ)^2-(τ (d i:ℂ))^2 := by
    rw [mul_assoc,←hd,hs];ring
  have st : (∑ i,(a i:ℂ)^2)=15 := by simp_rw [tr];rw [Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_add_distrib,orth,dt,dc];ring
  have sb : (∑ i,(b i:ℂ)^2)=3 := by
    have h : 5*(∑ i,(b i:ℂ)^2)=15 := by
      rw [Finset.mul_sum];simp_rw [rad];rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,orth,dt,dc];ring
    linear_combination h / 5
  have sm : ∑ i,(a i:ℂ)*(b i:ℂ)=5 := by
    apply mul_right_cancel₀ rn
    rw [Finset.sum_mul];simp_rw [mix];rw [Finset.sum_sub_distrib,dt,dc];ring
  apply permute_dimensions a b d zeroA zeroB unit pos _ (by exact_mod_cast st) (by exact_mod_cast sb) (by exact_mod_cast sm)
  intro i
  have h : 2*(d i:ℂ)=(a i:ℂ)+(b i:ℂ)*r := by rw [hs,←hd];ring
  dsimp only [r] at h
  exact_mod_cast h

end CatLib.RankFour.QuadraticConductor
