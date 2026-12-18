/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:24:05 +08:00
-/
module

public import CatLib.Modular.CategoricalVerlinde
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # The squared norm of a modular fusion table is the sum of its formal codegrees -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimensionOver ℂ r

include hm

theorem slice_norm (i : L) :
    (∑ j : L, ∑ k : L, (fusionMultiplicity ℂ i.rep j.rep k.rep:ℂ)^2) =
    ∑ a : L, S a i * S (fusionDualClass ℂ a) i / (d a)^2 := by
  let M := (Nat.castRingHom ℂ).mapMatrix (fusionMatrix ℂ (fusionDualClass ℂ i).rep) *
    (Nat.castRingHom ℂ).mapMatrix (fusionMatrix ℂ i.rep)
  have eq : M.trace = ∑ j : L, ∑ k : L, (fusionMultiplicity ℂ i.rep j.rep k.rep:ℂ)^2 := by
    unfold M
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.diag_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    have e := congrArg (fun m => m j k) (simpleFusionMatrix_dual ℂ i)
    change (fusionMultiplicity ℂ (fusionDualClass ℂ i).rep k.rep j.rep:ℤ) =
      (fusionMultiplicity ℂ i.rep j.rep k.rep:ℤ) at e
    change (fusionMultiplicity ℂ (fusionDualClass ℂ i).rep k.rep j.rep:ℂ) * _ = _
    rw [Int.natCast_inj.mp e,sq]
    rfl
  have inv := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sMatrix_over ℂ r hm)
  have tr : (S * M * S⁻¹).trace = M.trace := by
    rw [Matrix.trace_mul_cycle,Matrix.nonsing_inv_mul _ inv,Matrix.one_mul]
  rw [← eq,← tr]
  unfold M
  rw [← Matrix.mul_assoc, sMatrix_mul_fusionMatrix_over ℂ r,
    Matrix.mul_assoc, Matrix.mul_assoc,← Matrix.mul_assoc S, fusionMatrix_conjugation_over ℂ r hm,
    Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro a _
  rw [← sMatrix_move_dual_over ℂ r hm,div_mul_div_comm,mul_comm (S _ i),sq]

theorem table_norm {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    ((categoryTable ℂ e).normSq:ℂ) =
      ∑ a : L, (∑ i : L, ribbonSimpleDimension r i ^ 2) / ribbonSimpleDimension r a ^ 2 := by
  unfold FusionTable.normSq categoryTable
  push_cast
  trans ∑ i : L, ∑ a : L, S a i * S (fusionDualClass ℂ a) i / (d a)^2
  · refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [← slice_norm r hm]
    exact Fintype.sum_equiv e _ _ fun j => Fintype.sum_equiv e _ _ fun k => rfl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_div,sMatrix_orthogonality_over ℂ r hm,ite_eq_left rfl]

end CatLib.FusionCenter
