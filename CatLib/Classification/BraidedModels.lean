/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:46:32 +08:00
-/
module

public import CatLib.Classification.ForgetEquivalence
public import CatLib.Classification.ModelClasses
public import CatLib.FusionCategory.Grading.DiagonalSupport

/-! # Braided models with unique ribbon structures

For a table whose rows all have diagonal support, a list of pairwise
inequivalent braided models carrying twists already classifies the
ribbon categories. The induced map on classes forgets the actual twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual} {I : Type*}

/-- A family of ribbon realizations representing distinct underlying
braidings and meeting every braided equivalence class. -/
structure BraidedModels (P : I → RibbonRealization.{u,v,w} k h) : Prop where
  cover : ∀ Q : BraidedRealization.{u,v,w} k h, ∃ i, Nonempty (LinearBraidedEquivalence k Q.C (P i).C)
  separate : ∀ i j, Nonempty (LinearBraidedEquivalence k (P i).C (P j).C) → i = j

namespace BraidedModels
variable {P : I → RibbonRealization.{u,v,w} k h} (M : BraidedModels P)
include M

omit [IsAlgClosed k] in
theorem exists_ribbon (Q : BraidedRealization.{u,v,w} k h) :
    Nonempty (RibbonStructure Q.C) := by
  obtain ⟨i,⟨E⟩⟩ := M.cover Q
  exact ⟨(P i).ribbon.pullback E.equiv.functor⟩

omit [IsAlgClosed k] in
theorem unique (Q : BraidedRealization.{u,v,w} k h) :
    ∃! i, (BraidedRealization.braidedSetoid k h).r (P i).toBraidedRealization Q := by
  obtain ⟨i,⟨E⟩⟩ := M.cover Q
  refine ⟨i,⟨E.symm⟩,?_⟩
  rintro j ⟨F⟩
  exact M.separate j i ⟨F.trans E⟩

def braidedClasses : Quotient (BraidedRealization.braidedSetoid.{u,v,w} k h) ≃ I :=
  (ClassifiedBy.ofModels (fun i => (P i).toBraidedRealization) M.unique).labelsEquiv

def forgetEquiv (a : t.DiagonalSupport) :
    Quotient (RibbonRealization.ribbonSetoid.{u,v,w} k h) ≃
      Quotient (BraidedRealization.braidedSetoid.{u,v,w} k h) :=
  RibbonRealization.forgetEquivOfUniquePivot k h M.exists_ribbon
    (fun Q => a.unique_pivot Q.table_eq)

def ribbonClasses (a : t.DiagonalSupport) :
    Quotient (RibbonRealization.ribbonSetoid.{u,v,w} k h) ≃ I :=
  (M.forgetEquiv a).trans M.braidedClasses

theorem forget_bijective (a : t.DiagonalSupport) :
    Function.Bijective (RibbonRealization.forgetRibbon.{u,v,w} k h) :=
  (M.forgetEquiv a).bijective

omit [IsAlgClosed k] in
theorem card_braided :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{u,v,w} k h)) = Nat.card I :=
  Nat.card_congr M.braidedClasses

theorem card_ribbon (a : t.DiagonalSupport) :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{u,v,w} k h)) = Nat.card I :=
  Nat.card_congr (M.ribbonClasses a)

end BraidedModels
end CatLib.FusionTable
