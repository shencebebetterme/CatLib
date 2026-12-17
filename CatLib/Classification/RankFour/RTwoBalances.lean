/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:22:42 +08:00
-/
module

public import CatLib.Classification.RankFour.RTwoInduction
public import CatLib.Classification.RankFour.RTwoResidual

/-! # The first and second twist balances after removing the low rows of R₂ -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RTwo
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Apply the first indicator in the X and Z columns and the second
indicator in the X column to an induction matrix with the computed low
rows and remaining Gram entries. -/
theorem InductionData.roots_of_rows {I : Type*} [Fintype I] [DecidableEq I] (L : InductionData I)
    (low₁ : (∑ j : Fin 4,(L.c (L.B j).1 1:ℝ)*sizes j)=8+30*δ)
    (low₃ : (∑ j : Fin 4,(L.c (L.B j).1 3:ℝ)*sizes j)=12+42*δ)
    (progress : ∀ i∈L.Uᶜ,(L.c i 1:ℤ)+L.c i 3=2*(L.c i 2:ℤ))
    (squares : (∑ i∈L.Uᶜ,(L.c i 2:ℤ)^2)=26)
    (cross : (∑ i∈L.Uᶜ,(L.c i 2:ℤ)*((L.c i 3:ℤ)-L.c i 2))=4)
    (steps : (∑ i∈L.Uᶜ,((L.c i 3:ℤ)-L.c i 2)^2)=2)
    :
    ∃ ξ : Fin 18→ℂ,(∀ i,IsOfFinOrder (ξ i)) ∧
      ∑ i,ξ i= -2-2*(Real.sqrt 10:ℂ) ∧ ∃ t : ℤ,∑ i,ξ i^2= -2+(t:ℂ)*(Real.sqrt 10:ℂ) := by
  let H := L.Uᶜ
  let c := L.c
  let b (i) := c i 2
  let u (i) := (c i 3:ℤ)-c i 2
  let d (i : I) : ℂ := rowDim (c i)
  have nonzero i (hi : i∈H) : u i≠0 → 0<b i := by
    have h := progress i hi
    dsimp only [b,u,c]
    omega
  have x i (hi : i∈H) : (c i 1:ℂ)=(b i:ℂ)-u i := by
    have eq : (c i 1:ℤ)=(b i:ℤ)-u i := by
      have h := progress i hi; dsimp only [b,u,c]; omega
    exact_mod_cast eq
  have w i (hi : i∈H) : (c i 3:ℂ)=(b i:ℂ)+u i := by dsimp [u,b];push_cast;ring
  have hd i (hi : i∈H) : d i=3*(b i:ℂ)*(δ:ℂ)+2*(u i:ℂ) := by
    have un : c i 0=0 := by rw [show c i 0=L.c i 0 from rfl,L.unit,ite_eq_right (Finset.mem_compl.mp hi)]
    dsimp only [d,rowDim]; rw [Fin.sum_univ_four]
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,un,values,Matrix.cons_val]
    push_cast
    rw [x i hi,w i hi]
    change _=3*(c i 2:ℂ)*(δ:ℂ)+2*(u i:ℂ); dsimp only [b];ring
  let f (j : Fin 4) (k : ℕ) (i : I) := (c i j:ℂ)*d i*L.z i^k
  have low (j : Fin 4) (k : ℕ) : ∑ i∈L.U,f j k i=∑ t : Fin 4,(c (L.B t).1 j:ℂ)*(sizes t:ℂ) := by
    rw [Finset.sum_subtype L.U (fun _ => Iff.rfl),←L.B.sum_comp]
    exact Finset.sum_congr rfl fun t _ => by simp [f,d,c,L.one _ (L.B t).2,L.dim]
  have lowX (k : ℕ) : ∑ i∈L.U,f 1 k i=8+30*(δ:ℂ) := by rw [low]; exact_mod_cast low₁
  have lowZ : ∑ i∈L.U,f 3 1 i=12+42*(δ:ℂ) := by rw [low]; exact_mod_cast low₃
  have first (j : Fin 4) (ne : j≠0) : (∑ i∈L.U,f j 1 i)+(∑ i∈H,f j 1 i)=0 := by
    rw [Finset.sum_add_sum_compl]; simpa [f,d,c] using L.first j ne
  have one := first 1 (by decide)
  have three := first 3 (by decide)
  rw [lowX] at one
  rw [lowZ] at three
  obtain ⟨ε,he⟩ := L.second
  change ∑ i,f 1 2 i=_ at he
  rw [←Finset.sum_add_sum_compl L.U,lowX] at he
  have firstDiff : ∑ i∈H,(u i:ℂ)*(3*b i*(δ:ℂ)+2*u i)*L.z i = -(6*(δ:ℂ)+2) := by
    have eq : (∑ i∈H,f 3 1 i)-(∑ i∈H,f 1 1 i)=2*∑ i∈H,(u i:ℂ)*(3*b i*(δ:ℂ)+2*u i)*L.z i := by
      rw [←Finset.sum_sub_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by dsimp only [f];rw [x i hi,w i hi,hd i hi,pow_one];ring
    linear_combination (three-one-eq)/2
  have highX (k : ℕ) : ∑ i∈H,f 1 k i=∑ i∈H,((b i:ℂ)-u i)*(3*b i*(δ:ℂ)+2*u i)*(L.z i)^k :=
    Finset.sum_congr rfl fun i hi => by dsimp only [f];rw [x i hi,hd i hi]
  rw [highX] at one
  change _ + (∑ i∈H,f 1 2 i)=_ at he
  rw [highX] at he
  exact residual_roots H b u L.z L.torsion ε nonzero squares cross steps firstDiff (by simpa only [pow_one] using one) he

end CatLib.RankFour.RTwo
