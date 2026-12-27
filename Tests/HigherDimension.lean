/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:27:22 +08:00
-/
import CatLib.TwoCategory.Structural.Dimension.Components
import CatLib.TwoCategory.Structural.Dimension.Cyclotomic
import CatLib.TwoCategory.Structural.Dimension.Fusion
import CatLib.TwoCategory.Structural.Dimension.Pointed
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Finite

/-! Client checks for the Douglas–Reutter dimension and tensor translations. -/

noncomputable section
namespace HigherDimensionTests
open CategoryTheory CatLib CatLib.TwoCategory
universe u v

section Abstract
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (B : Type v) [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [FiniteSemisimple k B]

example : Finite (Components k B) := inferInstance

example (X Y : B) [SimpleObject X] [SimpleObject Y] (h : Linked X Y) :
    loopDim k X = componentDim k (componentOf k Y) := by
  rw [componentDim_componentOf]
  exact h.loopDim_eq k

example (X : B) [SimpleObject X] : dimension k B ≠ 0 := by
  let : Nonempty (Components k B) := ⟨componentOf k X⟩
  exact dimension_ne_zero k B

example (X : B) [SimpleObject X] : dimension k (Component X) = (loopDim k X)⁻¹ :=
  Component.dimension_eq k X

example [Bicategory.Strict B] {G : Gray.MonoidStructure B}
    (f : Gray.IsStronglyFusion k G) (c : Connected B) : dimension k B = 1 :=
  f.dimension_of_connected c

example [Bicategory.Strict B] {G : Gray.MonoidStructure B}
    (f : Gray.IsFusion k G) (c : Connected B) :
    dimension k B = 1 ↔ Gray.IsStronglyFusion k G :=
  f.dimension_eq_one_iff_stronglyFusion c

example [Bicategory.Strict B] {G : Gray.MonoidStructure B} {A : B}
    (h : Gray.HasTensorInverse G A) (f : Gray.IsStronglyFusion k G) :
    Subsingleton (SimpleClass (A ⟶ A)) := h.rank_one f

end Abstract

section Recognition
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (B : Type v) [Bicategory.{u+1,u+1} B] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [FiniteSemisimple k B]

example : dimension k B = Nat.card (Components k B) ↔
    ∀ X : B, SimpleObject X → Nonempty (Biequivalence (Component X) (TwoVect.{u,u+1} k)) :=
  dimension_eq_card_iff_components_twoVect k
    (FiniteSemisimple.complete (k := k)).1 (FinitePresemisimple.decomposition (k := k))

end Recognition

section Examples
abbrev C₂ := Multiplicative (ZMod 2)
abbrev V₄ := C₂ × C₂
abbrev S₃ := Equiv.Perm (Fin 3)

example : dimension ℂ (TwoVect.{0,1} ℂ) = 1 := TwoVect.dimension_eq ℂ

example : dimension ℂ (GradedTwoVect ℂ Empty) = 0 := by
  simp [GradedTwoVect.dimension_eq]

example : dimension ℂ (GradedTwoVect ℂ V₄) = 4 := by
  rw [GradedTwoVect.dimension_eq, show Nat.card V₄ = 4 by rw [Nat.card_eq_fintype_card]; decide]
  norm_num

example : dimension ℂ (GradedTwoVect ℂ S₃) = 6 := by
  rw [GradedTwoVect.dimension_eq]
  norm_num [S₃, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

example (ω : C₂ → C₂ → C₂ → ℂˣ) (h : IsAssociatorCocycle ω) :
    dimension ℂ (ModCat.{0,1} ℂ (TwistedGradedVec ω h)) = 1 / 2 := by
  rw [ModCat.dimension_twisted, show Nat.card C₂ = 2 by rw [Nat.card_eq_fintype_card]; decide]
  norm_num

end Examples
end HigherDimensionTests

open CatLib CatLib.TwoCategory
#print axioms AreCategoricallyMoritaEquivalent.intrinsicDim
#print axioms TwoCategory.Linked.loopDim_eq
#print axioms TwoCategory.loopDim_eq_one_iff
#print axioms TwoCategory.componentDim_componentOf
#print axioms TwoCategory.dimension
#print axioms TwoCategory.dimension_totallyPositive
#print axioms TwoCategory.dimension_ne_zero
#print axioms TwoCategory.dimension_eq_zero_iff
#print axioms TwoCategory.dimension_of_connected
#print axioms TwoCategory.dimension_bound
#print axioms TwoCategory.dimension_eq_card_iff
#print axioms TwoCategory.Biequivalence.componentEquiv
#print axioms TwoCategory.Biequivalence.dimension_eq
#print axioms TwoCategory.Component.dimension_eq
#print axioms TwoCategory.dimension_eq_sum_components
#print axioms TwoCategory.dimension_eq_one_iff_twoVect
#print axioms TwoCategory.dimension_eq_card_iff_components_twoVect
#print axioms TwoCategory.Gray.leftTensor_isBiequivalence
#print axioms TwoCategory.Gray.HasTensorInverse.loopEquivalence
#print axioms TwoCategory.Gray.HasTensorInverse.loopEquivalenceLinear
#print axioms TwoCategory.Gray.HasTensorInverse.rank_one
#print axioms TwoCategory.Gray.IsFusion.dimension_ne_zero
#print axioms TwoCategory.Gray.IsFusion.dimension_of_invertibles
#print axioms TwoCategory.Gray.IsStronglyFusion.all_invertible_iff
#print axioms TwoCategory.Gray.IsFusion.dimension_eq_one_iff_stronglyFusion
#print axioms TwoCategory.Gray.IsStronglyFusion.dimension_of_invertibles
#print axioms TwoCategory.Gray.IsStronglyFusion.dimension_of_connected
#print axioms TwoCategory.TwoVect.dimension_eq
#print axioms TwoCategory.GradedTwoVect.dimension_eq
#print axioms TwoCategory.ModCat.dimension_eq
#print axioms TwoCategory.ModCat.dimension_center
#print axioms TwoCategory.ModCat.dimension_of_morita
#print axioms TwoCategory.ModCat.dimension_twisted
#print axioms TwoCategory.ModCat.dimension_graded_mul_twisted

#print axioms CatLib.FusionCategory.intrinsicDim_arithmetic
#print axioms CatLib.TwoCategory.loopDim_arithmetic
#print axioms CatLib.TwoCategory.componentDim_arithmetic
#print axioms CatLib.TwoCategory.dimension_cyclotomic
