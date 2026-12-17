/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:56:19 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.SFamilyConstituents
public import CatLib.FusionCategory.Indicators.NonSelfDualMass
public import CatLib.Models.RankFour.Catalog

/-! # Classification of the S(m) family

The three character constituents of I(1) have known dimensions. Comparing
the coefficients of 1 and d in their restrictions counts the total copies
of the dual pair. The first two vanishing indicators bound the sum of
their contributions to the inductions of those two simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SFamily
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter InducedUnit
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Only the cyclic group ring and the even part S′ occur in the second
Larson family. -/
theorem parameter_le_one (x : Fin 4 ≃ SimpleClass C) (unit : x 0=fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i)=x (pairDual i))
    (p : PivotalStructure C) (hs : p.IsSpherical) {m : ℕ}
    (table : categoryTable ℂ x=dualPairTable 0 0 0 1 m m) : m≤1 := by
  by_contra! large
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨E⟩ := exists_embedding x unit dual p hs (by omega : 0<m) table
  obtain ⟨b,hb⟩ := three_constituents x unit p hs table E
  let d (s : SimpleClass C) : ℝ := ![1,1,E.d,E.d] (x.symm s)
  have val (s) : E.σ (pivotalDimension ℂ p s.rep)=(d s:ℂ) := by
    obtain ⟨i,rfl⟩ := x.surjective s
    rw [E.values]; fin_cases i <;> simp [d,Matrix.cons_val]
  have nonneg (s) : 0≤d s := by
    obtain ⟨i,rfl⟩ := x.surjective s
    fin_cases i <;> simp [d,Matrix.cons_val,E.pos.le]
  let n (i : Fin 4) (z : SimpleClass (Center C)) := restrictionCoeff ℂ (Center.forget C) (x i) z
  let q (z : SimpleClass (Center C)) := n 2 z+n 3 z
  let dim := restrictedDimension d
  have expr (z : SimpleClass (Center C)) :
      dim z=((n 0 z+n 1 z:ℕ):ℝ)+(q z:ℝ)*E.d := by
    dsimp only [dim,restrictedDimension]
    rw [←x.sum_comp,Fin.sum_univ_four]
    simp [d,Matrix.cons_val,n,q]; ring
  let coeff : Fin 3 → ℕ := ![2*m,m,m]
  have dims (j) : dim (b j).1= ![E.d^2,1+(m:ℝ)*E.d,1+(m:ℝ)*E.d] j :=
    Complex.ofReal_injective ((restrictedDimension_eq p E.σ val (b j).1).symm.trans (hb j))
  have copies (j) : q (b j).1=coeff j := by
    have df : dim (b j).1=1+(coeff j:ℝ)*E.d := by
      rw [dims]; fin_cases j <;> simp [coeff,Matrix.cons_val,E.square]
    let a : ℤ := n 0 (b j).1+n 1 (b j).1
    let c : ℤ := q (b j).1
    have eq : (a:ℝ)+c*E.d=(1:ℤ)+(coeff j:ℤ)*E.d := by
      simpa [a,c] using (expr (b j).1).symm.trans df
    have h : ((q (b j).1:ℕ):ℤ)=(coeff j:ℤ) := (E.compare eq).2
    exact_mod_cast h
  have total : ∑ j,d j^2=2+2*E.d^2 := by
    rw [←x.sum_comp,Fin.sum_univ_four]; simp [d,Matrix.cons_val]; ring
  have bound (i : Fin 4) (hu : i≠0) (hd : i≠pairDual i) :
      3*(∑ z∈inducedUnitSupport (C:=C), (n i z:ℝ)*dim z)≤d (x i)*(2+2*E.d^2) := by
    have ns : ¬Nonempty ((x i).rep ≅ (x i).repᘁ) := by
      intro e
      let := simple_rightDual ℂ (x i).rep
      have h : x i = fusionDualClass ℂ (x i) :=
        (x i).of_rep.symm.trans (SimpleClass.of_eq_iff.mpr e)
      exact hd (x.injective (h.trans (dual i)))
    simpa only [total] using nonSelfDual_inducedUnit_mass p hs E.σ val nonneg (x i)
      (fun h => hu (x.injective (h.trans unit.symm))) ns
  have b₂ := bound 2 (by decide) (by decide)
  have b₃ := bound 3 (by decide) (by decide)
  have overall : 3*(∑ z∈inducedUnitSupport (C:=C), (q z:ℝ)*dim z) ≤ 2*E.d*(2+2*E.d^2) := by
    simp only [q,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simp only [d,Equiv.symm_apply_apply,Matrix.cons_val] at b₂ b₃
    linarith only [b₂,b₃]
  have lower : (∑ j : Fin 3,(q (b j).1:ℝ)*dim (b j).1)≤
      ∑ z∈inducedUnitSupport (C:=C),(q z:ℝ)*dim z := by
    rw [Finset.sum_subtype (inducedUnitSupport (C:=C)) (fun _ => Iff.rfl)]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map b))
      (f:=fun z => (q z.1:ℝ)*dim z.1) (fun z _ _ => by
        rw [expr]; exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) E.pos.le)))
    simpa only [Finset.sum_map] using h
  rw [Fin.sum_univ_three] at lower
  simp [copies,dims,coeff,Matrix.cons_val] at lower
  have mp : (2:ℝ)≤m := by exact_mod_cast (show 2≤m by omega)
  have gap : 0<4*(m:ℝ)+(2*(m:ℝ)^2-8)*E.d := by
    have non : 0≤2*(m:ℝ)^2-8 := by nlinarith only [sq_le_sq₀ (by norm_num : (0:ℝ)≤2) (by positivity) |>.mpr mp]
    linarith only [mp,mul_nonneg non E.pos.le]
  have diff : 3*((2*(m:ℝ))*E.d^2+(m:ℝ)*(1+m*E.d)+(m:ℝ)*(1+m*E.d))-2*E.d*(2+2*E.d^2)
      =4*(m:ℝ)+(2*(m:ℝ)^2-8)*E.d := by linear_combination (-4*E.d-2*(m:ℝ))*E.square
  linarith only [lower,overall,gap,diff]

end CatLib.RankFour.SFamily
