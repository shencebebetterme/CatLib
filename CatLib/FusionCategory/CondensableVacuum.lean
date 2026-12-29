/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:48:27 +08:00
-/
module

public import CatLib.FusionCategory.CondensableOrder
public import CatLib.FusionCategory.Witt.Anisotropic

/-! # The vacuum class and complete anisotropy

Complete anisotropy means that the poset of connected étale algebra
classes has only its bottom element.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

namespace CondensableAlgebraClass

/-- The trivial algebra, viewed as a connected étale algebra. -/
theorem vacuum (k : Type*) [Field k] (C : Type*) [Category* C]
    [FusionCategory k C] [BraidedCategory C] :
    IsConnectedEtaleAlgebraObject k (𝟙_ C) :=
  isConnectedEtale_tensorUnit k (TensorCategory.unitEndEquiv C k).bijective

/-- Every algebra contains the vacuum via its unit. -/
instance : OrderBot (CondensableAlgebraClass k C) where
  bot := of (vacuum k C)
  bot_le x := by
    refine Quotient.inductionOn x ?_
    intro A
    have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
    let f : Mon.trivial C ⟶ A.obj := default
    exact (of_le_of_iff (vacuum k C) ha).mpr ⟨f.hom,f.isMonHom_hom⟩

theorem bot_eq_of_iff {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    (⊥ : CondensableAlgebraClass k C) = of ha ↔ Nonempty (Mon.trivial C ≅ Mon.mk A) :=
  of_eq_of_iff (vacuum k C) ha

@[simp] theorem fpDim_bot :
    fpDim (⊥ : CondensableAlgebraClass k C) = 1 := fusionFPDim_unit k

end CondensableAlgebraClass

open CondensableAlgebraClass

/-- Complete anisotropy is equivalent to uniqueness of the algebra class. -/
theorem completelyAnisotropic_iff_subsingleton :
    IsCompletelyAnisotropic k C ↔ Subsingleton (CondensableAlgebraClass k C) := by
  constructor
  · intro h
    have e (x : CondensableAlgebraClass k C) : ⊥ = x := by
      refine Quotient.inductionOn x ?_
      intro A
      have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
      exact (bot_eq_of_iff ha).mpr (h _ ha)
    exact ⟨fun x y => (e x).symm.trans (e y)⟩
  · intro hs A m ha
    exact (bot_eq_of_iff ha).mp (hs.elim _ _)

theorem completelyAnisotropic_iff_card :
    IsCompletelyAnisotropic k C ↔ Nat.card (CondensableAlgebraClass k C) = 1 := by
  rw [completelyAnisotropic_iff_subsingleton, Nat.card_eq_one_iff_unique]
  exact (and_iff_left ⟨⊥⟩).symm

end CatLib
