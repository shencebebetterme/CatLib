/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:41:18 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimeSquare
public import CatLib.Classification.RankThree.Consequences

/-! # The fusion ring in dimension four

A nonpointed complex fusion category of dimension four has rank three.
The rank-three classification identifies its actual based Grothendieck ring
as the Ising fusion ring. This does not classify its associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory RankThree
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (dim : fusionGlobalFPDim (C := C) ℂ = 4) (nonpointed : ¬ IsPointedTensorCategory (C := C))
include dim nonpointed

theorem rank_of_four_nonpointed : Fintype.card (SimpleClass C) = 3 := by
  have d (i : SimpleClass C) : fusionFPDim ℂ i.rep ^ 2 ≤ 2 := by
    rcases simple_sq_of_prime_square Nat.prime_two (C := C) (by norm_num; exact dim) i with h | h
    all_goals rw [h]; norm_num
  let u := fusionUnitClass (C := C) ℂ
  have unit : fusionFPDim ℂ u.rep = 1 :=
    (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  have total := dim
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))] at total
  change (∑ i : SimpleClass C, fusionFPDim ℂ i.rep ^ 2) = 4 at total
  have bound := Finset.sum_le_sum (s := Finset.univ.erase u) (fun i _ => d i)
  rw [← Finset.sum_erase_add (s := Finset.univ) _ (Finset.mem_univ u),unit,one_pow] at total
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    nsmul_eq_mul] at bound
  have lower : 2 ≤ Fintype.card (SimpleClass C) - 1 := by
    have r : (1 : ℝ) < ((Fintype.card (SimpleClass C) - 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast r : 1 < Fintype.card (SimpleClass C) - 1))
  have upper := rank_le_globalFPDim (C := C) ℂ
  rw [dim] at upper
  have up : Fintype.card (SimpleClass C) ≤ 4 := by exact_mod_cast upper
  have ne : Fintype.card (SimpleClass C) ≠ 4 := fun h => nonpointed
    ((pointed_iff_globalFPDim_eq_rank ℂ).mpr (by rw [dim,h]; norm_num))
  omega

/-- The nonpointed alternative of EGNO 9.14.9 at the level of the based ring. -/
theorem isingBasedRing_of_four_nonpointed :
    Nonempty (Categorification (RankThree.table_laws .ising).basedRingData ℂ C) :=
  (RankThree.category_dimension_classification (rank_of_four_nonpointed dim nonpointed) .ising).mpr dim

end CatLib.FusionGrading

