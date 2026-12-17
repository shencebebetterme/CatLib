/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:59:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CenterTowers
public import CatLib.FusionCategory.Grading.SolvableSubquotients

/-! # Tensor products and centers of solvable fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits DeligneTensorProduct MonoidalOpposite
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
    FusionCategory.reverseTensor FusionCategory.center FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C D P R : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} P] [Category.{u} R]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k P] [FusionCategory k R]

/-- Lift the tower of D to the second factor. The tower of C then
supplies the remaining steps from the second factor to the whole product. -/
theorem CyclicallyNilpotentSubcategory.deligne (k : Type u) [Field k] [IsAlgClosed k]
    {A B : Type (u+1)} [Category.{u} A] [Category.{u} B] [FusionCategory k A] [FusionCategory k B]
    (a : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty A))
    (b : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty B)) :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty (FusionProduct k A B)) := by
  rw [← leftLabels_top k A B]
  apply (leftLabels k A B).cyclicTower _ a
  rw [leftLabels_units]
  exact (TensorConstituents.ofFunctor k (rightFactor k A B)).cyclicTower b

variable [CharZero k]

/-- EGNO 9.8.5(i), closure under tensor products. -/
theorem IsSolvableFusion.deligne (a : IsSolvableFusion k C) (b : IsSolvableFusion k D) :
    IsSolvableFusion k (FusionProduct k C D) := by
  obtain ⟨X,t,e⟩ := a
  obtain ⟨Y,s,f⟩ := b
  exact solvable_of_cyclicPartner (t.deligne k s) (e.deligne f)

/-- A consequence of 9.8.5(i) used in the proof of (ii). -/
theorem IsSolvableFusion.center (h : IsSolvableFusion k C) :
    IsSolvableFusion k (Center C) := by
  obtain ⟨P,t,h⟩ := h
  have s := (TensorConstituents.reverse k P.carrier).cyclicallyNilpotent
    (TensorConstituents.reverse_surjective k) t
  exact solvable_of_cyclicPartner (t.deligne k s) h.centerProduct

end CatLib
