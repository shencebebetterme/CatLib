/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:15:18 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-! # Recognizing pointed fusion categories by counting tensor units of the skeleton -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- All simples are invertible exactly when the invertible classes account
for the entire Frobenius–Perron dimension. -/
theorem pointed_iff_card_units :
    IsPointedTensorCategory (C := C) ↔
      (Nat.card (Skeleton C)ˣ : ℝ) = fusionGlobalFPDim (C := C) k := by
  classical
  let := SimpleClass.fintype k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  constructor
  · intro h
    rw [← Nat.card_congr (simpleClassEquivTensorUnits h),Nat.card_eq_fintype_card,
      (pointed_iff_globalFPDim_eq_rank k).mp h]
  intro h
  let X (u : (Skeleton C)ˣ) := (fromSkeleton C).obj (u : Skeleton C)
  have val (u : (Skeleton C)ˣ) : toSkeleton (X u) = u := toSkeleton_fromSkeleton_obj _
  have sim (u : (Skeleton C)ˣ) : Simple (X u) :=
    ((isTensorInvertible_iff_isUnit (X u)).mpr (by rw [val]; exact u.isUnit)).simple
  let f (u : (Skeleton C)ˣ) : SimpleClass C := .of (X u)
  have inj : Function.Injective f := by
    intro u v e
    apply Units.ext
    rw [← val,← val]
    exact toSkeleton_eq_toSkeleton_iff.mpr (SimpleClass.of_eq_iff.mp e)
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := SimpleClass C)] at le
  exact (pointed_iff_globalFPDim_eq_rank k).mpr
    (le_antisymm (h.symm.trans_le (by exact_mod_cast le)) (rank_le_globalFPDim k))

end CatLib
