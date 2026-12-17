/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:22:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutComparison
public import CatLib.FusionCategory.Frobenius.OuterEndpoints

/-! # Weighted variation and middle loss at a tensor cut

The bound on normalized variation holds for every nonzero subquotient.
The middle defect uses exactly the same reference bases, with no
additional assumption about the two orders of the filtration.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates.CutPair
open CategoryTheory MonoidalCategory Limits Module ScalarLift
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {U V S H L R Z : C}
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {D : SimpleClass C → C} {u : ∀ a, D a ⟶ a.rep}
    {i : S ⟶ U} {l : H ⟶ V}

section Variation
variable {a : S ⟶ L} {b : H ⟶ R} {e : Z ≅ L ⊗ R}
    (c : ∀ j, t.CutPair u i l a b e j)

def total : ℝ :=
  ∑ j, fusionFPDim k j.rep * detValue (realAbv w) (c j).actual (c j).reference

def variation : ℝ := total c / fusionFPDim k Z

theorem total_bounds : 0 ≤ total c ∧ total c ≤ Real.log (t.K ^ 18 : ℝ≥0) * fusionFPDim k Z := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (fusionFPDim_rep_pos k j).le (c j).nonneg
  rw [fusionFPDim_sum_simples k, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc, mul_comm _ (fusionFPDim k j.rep)]
  exact mul_le_mul_of_nonneg_left (c j).upper (fusionFPDim_rep_pos k j).le

theorem variation_bound (hz : ¬ IsZero Z) :
    |variation c| ≤ Real.log (t.K ^ 18 : ℝ≥0) := by
  have hp := fusionFPDim_pos_of_nonzero k Z hz
  rw [variation, abs_of_nonneg (div_nonneg (total_bounds c).1 hp.le), div_le_iff₀ hp]
  exact (total_bounds c).2

end Variation

section Defect
variable {P B M : C} (q : P ⟶ B) [IsSplitEpi q]
    {a : S ⟶ L ⊗ P} {b : H ⟶ (Pᘁ : C) ⊗ (M ⊗ R)}
    (c : ∀ j, t.CutPair u i l a b (cutIso (k := k) L M R P (Pᘁ : C)) j)

def square (j : SimpleClass C) : FiltrationSquare :=
  FiltrationSquare.ofSubmodules (realAbv w) (realAbv_nonarchimedean t.norm_nonarchimedean)
    (c j).actual (c j).reference _ _
    (ScalarLift.middle_splits L M R _ (realAbv_nonarchimedean t.norm_nonarchimedean) q
      (c j).reference (c j).split)

def weightedSquare : FiltrationSquare :=
  FiltrationSquare.weighted (square q c) (fun j => fusionFPDim k j.rep)
    (fun j => (fusionFPDim_rep_pos k j).le)

theorem ambient_total : (weightedSquare q c).ambient = total c := rfl

theorem weighted_loss (hn : 𝟙 P ≠ 0) {W : C} {n : SimpleClass C → ℕ}
    (e f fixed : ∀ j : SimpleClass C, Basis (Fin (n j)) k (j.rep ⟶ W))
    (ρ : ∀ j : SimpleClass C, (j.rep ⟶ (around (k := k) L M R).obj (𝟙_ C)) →ₗ[k] (j.rep ⟶ W))
    (insert : ∀ j x, ∃ y, ρ j y = x ∧ coordSupNorm (realAbv w) (c j).actual
      (y ≫ (around (k := k) L M R).map (η_ P (Pᘁ))) ≤ coordSupNorm (realAbv w) (e j) x)
    (contract : ∀ (j : SimpleClass C) (y : j.rep ⟶ (around (k := k) L M R).obj (T q)),
      coordSupNorm (realAbv w) (f j) (ρ j (y ≫ (around (k := k) L M R).map (ScalarLift.scalar q))) ≤
        coordSupNorm (realAbv w) (c j).actual (y ≫ (around (k := k) L M R).map (embed q))) :
    (∑ j, fusionFPDim k j.rep * detValue (realAbv w) (e j) (fixed j)) -
      (∑ j, fusionFPDim k j.rep * detValue (realAbv w) (f j) (fixed j)) ≤
        (weightedSquare q c).theta := by
  rw [weightedSquare, FiltrationSquare.theta_weighted, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub, detValue_sub_eq]
  refine mul_le_mul_of_nonneg_left ?_ (fusionFPDim_rep_pos k j).le
  exact middle_loss q (aroundAdj (k := k) L M R) _
    (realAbv_nonarchimedean t.norm_nonarchimedean) (e j) (f j) (c j).actual
    (c j).reference hn (ScalarLift.middle_splits L M R _ (realAbv_nonarchimedean
      t.norm_nonarchimedean) q (c j).reference (c j).split) (ρ j) (insert j) (contract j)

end Defect
end CatLib.Frobenius.WordCoordinates.CutPair
