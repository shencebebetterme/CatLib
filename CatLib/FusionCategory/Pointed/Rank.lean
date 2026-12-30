/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:06:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Basic
public import CatLib.FusionCategory.Dimension.Epimorphism
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # When rank attains the global FP dimension

Express the intrinsic lower bound on FP dimensions and the
rank criterion for pointedness using simple representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
open TensorCategory.FrobeniusPerron
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

omit [IsAlgClosed k] in
/-- Invertible simple representatives have FP dimension one since d(Xᘁ) = d(X)
and d(Xᘁ ⊗ X) = 1. -/
theorem fusionFPDim_rep_of_invertible (i : SimpleClass C)
    (inv : IsTensorInvertible i.rep) : fusionFPDim k i.rep = 1 := by
  let := AdmitsFusion.ofExisting k C
  exact (isInvertible_iff_FPdim_eq_one k i.rep).mp inv

omit [IsAlgClosed k] in
/-- Every simple contributes at least one to the global FP dimension. -/
theorem one_le_fusionFPDim_sq (i : SimpleClass C) : 1 ≤ fusionFPDim k i.rep ^ 2 := by
  let := AdmitsFusion.ofExisting k C
  exact one_le_pow₀ (one_le_FPdim k i.rep (Simple.not_isZero _))

omit [IsAlgClosed k] in
/-- For a simple object, being invertible is equivalent to `FPdim(X)² = 1`. -/
theorem simple_invertible_iff_fpDim_sq_one (X : C) [Simple X] :
    IsTensorInvertible X ↔ fusionFPDim k X ^ 2 = 1 := by
  let := AdmitsFusion.ofExisting k C
  rw [isInvertible_iff_FPdim_eq_one k]
  change fusionFPDim k X = 1 ↔ _
  exact ⟨fun h => by rw [h,one_pow], fun h =>
    le_antisymm (by nlinarith) (one_le_FPdim k X (Simple.not_isZero _))⟩

omit [IsAlgClosed k] in
/-- A simple representative of squared FP dimension one is invertible. -/
theorem tensorInvertible_of_fusionFPDim_sq (i : SimpleClass C) (e : fusionFPDim k i.rep ^ 2 = 1) :
    IsTensorInvertible i.rep :=
  (simple_invertible_iff_fpDim_sq_one k _).mpr e

variable [Fintype (SimpleClass C)]

omit [IsAlgClosed k] in
/-- Rank is a lower bound on FPdim(C). -/
theorem rank_le_globalFPDim : (Fintype.card (SimpleClass C) : ℝ) ≤ fusionGlobalFPDim (C := C) k := by
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : SimpleClass C) _ =>
    one_le_fusionFPDim_sq k i)

/-- Equality in the rank bound holds exactly for pointed categories. -/
theorem pointed_iff_globalFPDim_eq_rank :
    IsPointedTensorCategory (C := C) ↔
      fusionGlobalFPDim (C := C) k = (Fintype.card (SimpleClass C) : ℝ) := by
  let := AdmitsFusion.ofExisting k C
  simpa only [simpleRank,Nat.card_eq_fintype_card] using
    isPointed_iff_FPdimCat_eq_rank (C := C) k

omit [IsAlgClosed k] in
/-- A fusion category has `FPdim(C) ≥ 1` since its tensor unit is simple. -/
theorem one_le_fusionGlobalFPDim (C : Type*) [Category* C] [FusionCategory k C] :
    1 ≤ fusionGlobalFPDim (C := C) k := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass k⟩
  exact le_trans (by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (SimpleClass C)))
    (rank_le_globalFPDim k)

end CatLib
