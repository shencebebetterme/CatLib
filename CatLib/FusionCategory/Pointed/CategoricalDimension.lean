/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:01:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.FusionCategory.Dimension.SquaredNorm.Invertible
public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-! # The intrinsic dimension of a pointed category

Compare the triangle identities for the two duality pairings on an
invertible object. Their closure scalars multiply to one over any
field. Thus the global dimension is the order of the grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [Category* C] [FusionCategory k C]

theorem IsTensorInvertible.squaredNorm_eq_one {X : C} [Simple X] (h : IsTensorInvertible X)
    (s : X ≅ (doubleDual C).obj X) : squaredNormOfIso k s = 1 := by
  let := AdmitsFusion.ofExisting k C
  exact TensorCategory.squaredNormOfIso_eq_one_of_isInvertible k h s

theorem categoricalDimOfIso_of_pointed (pt : IsPointedTensorCategory (C := C))
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso k s = (Nat.card (Skeleton C)ˣ : k) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := FusionCategory.simpleUnit (k := k) (C := C)
  have one (i) : squaredNormOfIso k (s i) = 1 := (pt i.rep inferInstance).squaredNorm_eq_one (s i)
  rw [← Nat.card_congr (simpleClassEquivTensorUnits pt), Nat.card_eq_fintype_card]
  simp [categoricalDimOfIso,one]

/-- For a pointed category the intrinsic global dimension is its rank,
also when the characteristic divides the order of the group. -/
theorem FusionCategory.intrinsicDim_of_pointed [IsAlgClosed k]
    (pt : IsPointedTensorCategory (C := C)) :
    TensorCategory.globalDim k C = (Nat.card (Skeleton C)ˣ : k) := by
  rw [FusionCategory.intrinsicDim_eq k C (simpleDoubleDualIso k),
    categoricalDimOfIso_of_pointed pt]

end CatLib
