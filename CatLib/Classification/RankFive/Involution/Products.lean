/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:24:34 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Rule
public import CatLib.FusionRing.Table.PositiveCharacter

/-!
# Characters fixed by the rank-five involution

The three products of the two orbit representatives give the equations
used for the dimension character and its conjugates. Compare S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, equation (10.1), p. 19.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Parameters

variable (p : Parameters)

/-- Products evaluated on a character with the involution in its kernel.
Here `x` is the common value on the moving pair and `z` on the fixed label. -/
structure Products {K : Type*} [CommRing K] (x z : K) : Prop where
  xx : x ^ 2 = 1 + (p.n : K) * x + p.m * z
  xz : x * z = 2 * p.m * x + p.r * z
  zz : z ^ 2 = 2 + 2 * p.r * x + p.l * z

theorem products_of_row {K : Type*} [CommRing K] {v : Fin 5 → K}
    (mul : ∀ i j, v i * v j = ∑ k, (p.table i j k : K) * v k)
    (one : v 0 = 1) (pos : v 1 = 1) : p.Products (v 3) (v 2) := by
  have eq : v 4 = v 3 := by simpa [table,Fin.sum_univ_five,pos] using (mul 1 3).symm
  constructor
  · rw [sq,mul]
    cases h : p.dualSwap <;> simp [table,Fin.sum_univ_five,h,eq,one,pos,n] <;> ring
  · rw [mul]
    simp [table,Fin.sum_univ_five,eq]
    ring
  · rw [sq,mul]
    simp [table,Fin.sum_univ_five,eq,one,pos]
    ring

/-- The remaining associativity equation, read off from `(XZ)Z = X(Z²)`. -/
theorem balance (h : p.table.Laws 0 (dual p.dualSwap)) :
    2 * p.m ^ 2 + p.r ^ 2 = 1 + p.n * p.r + p.m * p.l := by
  have q := h.assoc 3 2 2 3
  simp [table,Fin.sum_univ_five] at q
  unfold n
  nlinarith

end Parameters

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (o : InvolutionOrbit C)

/-- Dimension of the moving label. -/
abbrev w : ℝ := fusionFPDim ℂ (o.label 3).rep

/-- Dimension of the fixed label. -/
abbrev z : ℝ := fusionFPDim ℂ (o.label 2).rep

theorem products : o.parameters.Products o.w o.z := by
  have h := o.table_laws.fpDim_dimensionCharacter
  rw [← o.eq_table] at h
  have hm := h.2
  simp only [categoryTable_fpDim] at hm
  rw [o.eq_table] at hm
  exact o.parameters.products_of_row (v := fun i => fusionFPDim ℂ (o.label i).rep)
    hm (fusionFPDim_rep_of_invertible ℂ _ ((o.inv 0).mpr (by decide)))
    (fusionFPDim_rep_of_invertible ℂ _ o.point)

end CatLib.RankFive.InvolutionOrbit
