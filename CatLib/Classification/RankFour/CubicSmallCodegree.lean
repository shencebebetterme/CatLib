/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:37:01 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicDimensionRows
public import CatLib.Classification.RankFour.FixedQuadraticDescent

/-! # A rational codegree at most two forces the rank-four cutoff -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization IntermediateField Matrix
open scoped Classical IntermediateField

/-- Undo one complex embedding in the orthogonality relation with the
rational row. -/
theorem Parameters.CubicFrame.rational_orthogonal {P : Parameters} {d : Fin 4 → ℂ}
    (F : Parameters.CubicFrame P d) : ∑ i,(F.r i:ℂ)*d i=0 := by
  apply (F.τ 0).injective
  simp only [map_sum,map_mul,map_intCast,map_zero]
  exact F.orthogonal 0 ((0:Fin 3).succ) (Fin.ne_of_val_ne (by decide))

private theorem one_at_small_codegree (r : Fin 4 → ℤ) (one : r 0=1)
    (d : Fin 4 → ℝ) (un : d 0=1) (pos : ∀ i,0<d i)
    (low : ∑ i,r i^2≤2) (orth : ∑ i,(r i:ℝ)*d i=0) :
    ∃ i≠0,d i=1 := by
  simp [Fin.sum_univ_four,one] at low
  norm_num [Fin.sum_univ_four,one,un] at orth
  have small (t : ℤ) (h : t^2≤1) : t = -1 ∨ t=0 ∨ t=1 := by
    have lo : -1≤t := by nlinarith [sq_nonneg (t+1)]
    have hi : t≤1 := by nlinarith [sq_nonneg (t-1)]
    omega
  have low1 : r 1^2≤1 := by linarith [sq_nonneg (r 2),sq_nonneg (r 3)]
  have low2 : r 2^2≤1 := by linarith [sq_nonneg (r 1),sq_nonneg (r 3)]
  have low3 : r 3^2≤1 := by linarith [sq_nonneg (r 1),sq_nonneg (r 2)]
  rcases small _ low1 with h1|h1|h1 <;> rcases small _ low2 with h2|h2|h2 <;>
    rcases small _ low3 with h3|h3|h3 <;> norm_num [h1,h2,h3] at low <;>
    norm_num [h1,h2,h3] at orth
  all_goals first
    | exact ⟨1,by decide,by linarith [pos 1,pos 2,pos 3]⟩
    | exact ⟨2,by decide,by linarith [pos 1,pos 2,pos 3]⟩
    | exact ⟨3,by decide,by linarith [pos 1,pos 2,pos 3]⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A rational ordinary character of codegree at most two is orthogonal to
the positive dimension row only if a nonunit simple has dimension one.
The existing invertible-object descent then gives the unbounded cutoff. -/
theorem cubic_small_ordinary_codegree_cutoff (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (F : Parameters.CubicFrame (Parameters.read (ordinaryTensor e))
      (fun i => (fusionFPDim ℂ (e i).rep:ℂ))) (low : ∑ i,F.r i^2≤2) :
    fusionGlobalFPDim (C:=C) ℂ < 1000 := by
  let d (i : Fin 4) := fusionFPDim ℂ (e i).rep
  have real : ∑ i,(F.r i:ℝ)*d i=0 := by exact_mod_cast F.rational_orthogonal
  let dim := dimensionCharacters sd
  have char : (categoryTable ℂ e).DimensionCharacter (fun i => dim.ordinary (e i)) :=
    ⟨fun i => dim.positive _,fun i j => (dim.ordinary_product (e i) (e j)).trans
      (e.sum_comp (fun k => (fusionMultiplicity ℂ (e i).rep (e j).rep k.rep : ℝ)*dim.ordinary k)).symm⟩
  have hd (i) : d i = dim.ordinary (e i) := (categoryTable_fpDim ℂ e i).symm.trans (char.fpDim_eq i)
  have p (i) : 0 < d i := (hd i) ▸ dim.positive _
  have un : d 0=1 := by rw [hd,hu];exact dim.ordinary_unit
  obtain ⟨i,ne,eq⟩ := one_at_small_codegree F.r F.rational.1 d un p low real
  apply nonspherical_invertible_dimension_bound sd ((Fintype.card_congr e).symm.trans (Fintype.card_fin 4)) (e i)
  · exact fun h => ne (e.injective (h.trans hu.symm))
  · apply invertible_of_dimension_one
    change fusionFPDim ℂ (e i).rep=1 at eq
    rwa [fusionFPDim_eq_basedRing,fusionObjectClass_rep] at eq
  · exact ns

end CatLib.RankFour
