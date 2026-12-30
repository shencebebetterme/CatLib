/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:24:14 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationChoices
public import CatLib.FusionCategory.Grothendieck.MarkingTransport
public import CatLib.FusionCategory.Grothendieck.RealizationResize

/-! # Counting lifts when all braidings have one underlying tensor class

The fiber of the forgetful map counts braidings or pairs consisting of
a braiding and a ribbon structure up to tensor autoequivalence.
-/

@[expose] public section
namespace CatLib.FusionTable
open CategoryTheory
open scoped Classical
universe u v w

variable {k : Type w} [Field k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}

local notation "U" => BraidedRealization.forgetBraiding k h
local notation "V" => RibbonRealization.forgetRibbon k h
local notation "BC" => Quotient (BraidedRealization.braidedSetoid k h)

/-- Every braided realization has tensor class `x`. -/
def OnlyBraidable (x : Quotient (Realization.tensorSetoid.{u,v} k h)) : Prop :=
  ∀ y : Quotient (BraidedRealization.braidedSetoid.{u,v} k h), (U) y = x

namespace OnlyBraidable
variable {x : Quotient (Realization.tensorSetoid.{u,v} k h)} (a : OnlyBraidable x)
include a

theorem image_iff (b : Quotient (BraidedRealization.braidedSetoid.{u,v} k h))
    (z : Quotient (Realization.tensorSetoid.{u,v} k h)) :
    (∃ y : (BC), (U) y = z) ↔ z = x :=
  ⟨fun ⟨y,e⟩ => e.symm.trans (a y),fun e => ⟨b,(a b).trans e.symm⟩⟩

/-- Suppose the unique braidable tensor class is also the only one with
a single marking. Then braidability detects the lifting of every table
symmetry. The fiber calculation can use a model in different universes. -/
theorem labelHom_surjective_iff [IsAlgClosed k]
    (b : Quotient (BraidedRealization.braidedSetoid.{u,v} k h))
    (single : ∀ z, Nat.card {y // Realization.forgetMarking.{u,v} k h y = z} = 1 ↔ z = x)
    (P : Realization k h) (Q : Realization.{u,v} k h)
    (e : TensorCategory.IsTensorEquivalent k P.C Q.C) :
    Function.Surjective P.labelHom ↔ Nonempty (BraidedCategory P.C) := by
  rw [P.labelHom_surjective_iff_of_tensor Q e,e.braidable_iff,Q.labelHom_surjective_iff_card_fiber,
    single,Q.braidable_iff,a.image_iff b]

omit a in
/-- Marking counts in fixed universes can detect braidability and
lifting of label permutations in *all* universes. Only the exceptional
class must have a single marking. Other fibers may have any size
different from one, including a size that varies with the class. -/
theorem labelHom_surjective_iff_of_counts [IsAlgClosed k]
    {x' : Quotient (Realization.tensorSetoid.{max u w,max v w} k h)}
    (only : OnlyBraidable x')
    (b : Quotient (BraidedRealization.braidedSetoid.{max u w,max v w} k h))
    {m : Quotient (Realization.tensorSetoid.{max u w,max v w} k h) → ℕ}
    (size : ∀ z, Nat.card {y // Realization.forgetMarking.{max u w,max v w} k h y = z} =
      if z = x' then 1 else m z) (other : ∀ z, z ≠ x' → m z ≠ 1)
    (P : Realization k h) :
    Function.Surjective P.labelHom ↔ Nonempty (BraidedCategory P.C) := by
  apply only.labelHom_surjective_iff b _ P (Realization.resize.{u,v} P)
    (Realization.resize_equivalent.{u,v} P).symm
  intro z
  rw [size]
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (other z ‹_›) ‹_›

theorem card_fiber {A : Type*} (f : A → Quotient (BraidedRealization.braidedSetoid.{u,v} k h))
    {d : ℕ} (size : Nat.card A = d)
    (z : Quotient (Realization.tensorSetoid.{u,v} k h)) :
    Nat.card {y : A // (U) (f y) = z} = if z = x then d else 0 := by
  split_ifs with e
  · let g : {y : A // (U) (f y) = z} ≃ A :=
      Equiv.subtypeUnivEquiv fun y => (a (f y)).trans e.symm
    exact (Nat.card_congr g).trans size
  · let : IsEmpty {y : A // (U) (f y) = z} :=
      ⟨fun y => e (y.property.symm.trans (a _))⟩
    exact Nat.card_of_isEmpty

theorem card_braidings {d : ℕ} (size : Nat.card (Quotient (BraidedRealization.braidedSetoid.{u,v} k h)) = d)
    (P : Realization.{u,v} k h) :
    Nat.card (Quotient P.braidingSetoid) = if Quotient.mk _ P = x then d else 0 :=
  (Nat.card_congr P.braidingClasses).trans (a.card_fiber id size _)

theorem card_ribbon_choices {d : ℕ} (size : Nat.card (Quotient (RibbonRealization.ribbonSetoid.{u,v} k h)) = d)
    (P : Realization.{u,v} k h) :
    Nat.card (Quotient P.ribbonChoiceSetoid) = if Quotient.mk _ P = x then d else 0 :=
  (Nat.card_congr P.ribbonChoiceClasses).trans (a.card_fiber (V) size _)

theorem card_nonbraidable (b : Quotient (BraidedRealization.braidedSetoid.{u,v} k h)) {m : ℕ}
    (e : Quotient (Realization.tensorSetoid.{u,v} k h) ≃ Fin m) :
    Nat.card {z : Quotient (Realization.tensorSetoid.{u,v} k h) //
      ¬ ∃ y : (BC), (U) y = z} = m - 1 := by
  let g := e.subtypeEquiv (p := fun z => ¬ ∃ y : (BC), (U) y = z)
    (q := fun i => i ≠ e x) (fun z => by rw [a.image_iff b,e.injective.ne_iff])
  rw [Nat.card_congr g,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
    Fintype.card_fin,Fintype.card_unique]

end OnlyBraidable
end CatLib.FusionTable
