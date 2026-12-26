/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:31:28 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Dimension

/-! # Rank of an equivariantization

For a tensor functor F with right adjoint U, each row of its multiplicity
matrix is nonzero and has FP-weighted sum equal to the source dimension.
These two observations bound the sum of squares in each column. For the
forgetful functor out of an equivariantization the bound is the group order.
Compare quantum-topology R227 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D]

section Tensor
variable {F : C ⥤ D} {U : D ⥤ C} [F.Additive] [F.Linear k] [F.Monoidal]
    (adj : F ⊣ U)
local notation "I" => SimpleClass C
local notation "J" => SimpleClass D
local notation "m" => (fun (i : I) (j : J) =>
  Module.finrank k (SimpleClass.rep i ⟶ U.obj (SimpleClass.rep j)))
include adj

theorem fusionFPDim_tensor_adjoint_row [Fintype J] (i : I) :
    ∑ j : J, (m i j : ℝ) * fusionFPDim k j.rep = fusionFPDim k i.rep :=
  (fusionFPDim_adjoint_row k adj i).symm.trans
    (fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm _)

/-- The squared length of a column is bounded by the dimension ratio of
the right adjoint on the corresponding simple. -/
theorem sum_sq_tensor_adjoint_column_le [Fintype I] (j : J) {B : ℝ}
    (h : fusionFPDim k (U.obj j.rep) ≤ B * fusionFPDim k j.rep) :
    ∑ i : I, (m i j : ℝ) ^ 2 ≤ B := by
  let := SimpleClass.fintype k D
  apply le_of_mul_le_mul_right _ (fusionFPDim_rep_pos k j)
  refine le_trans ?_ h
  rw [fusionFPDim_sum_simples k (U.obj j.rep), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← fusionFPDim_tensor_adjoint_row k adj i]
  exact Finset.single_le_sum (f := fun l : J => (m i l : ℝ) * fusionFPDim k l.rep)
    (fun l _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos k l).le) (Finset.mem_univ j)

/-- A uniform expansion bound on simple objects under the right adjoint
bounds the rank of the source of a tensor functor. -/
theorem rank_le_of_tensor_adjoint {N : ℕ}
    (h : ∀ j : J, fusionFPDim k (U.obj j.rep) ≤ N * fusionFPDim k j.rep) :
    Nat.card I ≤ N * Nat.card J := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  have row (i : I) : 1 ≤ ∑ j : J, (m i j : ℝ) ^ 2 := by
    have hit : ∃ j, m i j ≠ 0 := by
      by_contra! hz
      have e := fusionFPDim_tensor_adjoint_row k adj i
      simp only [hz, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at e
      exact (fusionFPDim_rep_pos k i).ne e
    obtain ⟨j,hj⟩ := hit
    have hm : 1 ≤ (m i j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    exact (one_le_pow₀ hm (n := 2)).trans (Finset.single_le_sum
      (f := fun j => (m i j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have e : (Fintype.card I : ℝ) ≤ (N : ℝ) * Fintype.card J := by
    calc
      _ = ∑ _ : I, (1 : ℝ) := by simp
      _ ≤ ∑ i : I, ∑ j : J, (m i j : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => row i
      _ ≤ ∑ _ : J, (N : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun j _ => sum_sq_tensor_adjoint_column_le k adj j (h j)
      _ = _ := by simp [mul_comm]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast e

end Tensor

/-- Equivariantization increases rank by at most a factor of the group order.
The characteristic may be positive and prime to the group order. -/
theorem EquivariantObject.rank_le (G C : Type*) [Group G] [Fintype G] [Category* C]
    [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [NeZero (Fintype.card G : k)] :
    Nat.card (SimpleClass (EquivariantObject G C)) ≤ Fintype.card G * Nat.card (SimpleClass C) := by
  apply rank_le_of_tensor_adjoint k (coinductionAdjunction G C)
  exact fun j => (fpDim_induction k G j.rep).le

end CatLib
