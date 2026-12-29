/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:26:26 +08:00
-/
module

public import CatLib.Classification.Modular.BraidedAdmission
public import CatLib.FusionCategory.BraidedResize

/-! # Arbitrary object and morphism universes for braided classes

Both universes can be chosen independently. Passing to a small model
and lifting its objects and morphisms preserves the linear braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedRankModel
open CategoryTheory TensorCategory
open scoped CatLib.LinearTransport
attribute [local instance] Abelian.hasFiniteBiproducts uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u v u' v'
variable {n : ℕ} {C D : Type*}
    [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    (hc : IsMugerNondegenerate C) (rc : Nat.card (SimpleClass C) = n)
    (hd : IsMugerNondegenerate D) (rd : Nat.card (SimpleClass D) = n)

include rc in
/-- Choose the two universes independently while preserving the braiding. -/
theorem exists_model_in :
    ∃ P : BraidedRankModel.{u,v} n, Nonempty (LinearBraidedEquivalence ℂ P.carrier C) := by
  let := MultifusionCategory.essentiallySmall ℂ C
  let E := (equivSmallModel.{0} C).trans (ULiftHomULiftCategory.equiv.{v,u} _)
  let e := Monoidal.equivalenceTransported E
  let := FusionCategory.ofMonoidalEquivalence ℂ e.symm
  let := BraidedCategory.ofFullyFaithful e.symm.functor
  let : e.symm.functor.Braided := braidedOfFullyFaithful e.symm.functor

  let B := Monoidal.Transported E
  let b := BraidedFusionCategory.ofExisting ℂ B
  let := BraidedFusionCategory.ofExisting ℂ C
  have r : Nat.card (SimpleClass B) = n :=
    (Nat.card_congr (SimpleClass.equivOfEquivalence e.symm)).trans rc
  exact ⟨{ carrier := B, rank := r },⟨{ equiv := e.symm }⟩⟩

namespace Nondegenerate

include hc rc in
theorem exists_model_in :
    ∃ P : Nondegenerate.{u,v} n, Nonempty (LinearBraidedEquivalence ℂ P.val.carrier C) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨P,⟨e⟩⟩ := BraidedRankModel.exists_model_in.{u,v} rc
  exact ⟨⟨P,Frobenius.nondegenerate_pullback ℂ e.equiv hc⟩,⟨e⟩⟩

/-- Canonical standard class of a nondegenerate braiding. No ribbon
structure is specified. -/
def classOf : Classes.{1,0} n :=
  Quotient.mk _ (exists_model_in hc rc).choose

theorem classOf_eq_iff :
    classOf hc rc = classOf hd rd ↔ IsBraidedEquivalent ℂ C D := by
  obtain ⟨E⟩ := (exists_model_in.{1,0} hc rc).choose_spec
  obtain ⟨F⟩ := (exists_model_in.{1,0} hd rd).choose_spec
  rw [classOf,classOf,Quotient.eq,isBraidedEquivalent_iff_nonempty]
  exact ⟨fun ⟨L⟩ => ⟨E.symm.trans (L.trans F)⟩,fun ⟨L⟩ => ⟨E.trans (L.trans F.symm)⟩⟩


@[simp] theorem classOf_model (P : Nondegenerate.{1,0} n) :
    classOf P.property P.val.rank = Quotient.mk _ P :=
  Quotient.sound (exists_model_in.{1,0} P.property P.val.rank).choose_spec

theorem classOf_modular {A : Type*} [Category* A] [BraidedFusionCategory ℂ A]
    {r : RibbonStructure A} (h : r.IsModular ℂ) (rank : Nat.card (SimpleClass A) = n) :
    classOf (r.isMugerNondegenerate_of_isModular ℂ h) rank =
      ModularRankModel.admitBraided (ModularRankModel.braidedClassOf h rank) := by
  let nd := r.isMugerNondegenerate_of_isModular ℂ h
  obtain ⟨E⟩ := (exists_model_in.{1,0} nd rank).choose_spec
  obtain ⟨F,_⟩ := (ModularRankModel.exists_standard h rank).choose_spec
  exact Quotient.sound ⟨E.trans F.symm⟩

/-- Choose a representative in any pair of universes. -/
def resize (P : Nondegenerate.{u',v'} n) : Nondegenerate.{u,v} n :=
  (exists_model_in.{u,v} P.property P.val.rank).choose

theorem resize_equivalent (P : Nondegenerate.{u',v'} n) :
    Nonempty (LinearBraidedEquivalence ℂ (resize.{u,v} P).val.carrier P.val.carrier) :=
  (exists_model_in.{u,v} P.property P.val.rank).choose_spec


/-- Universes of both objects and morphisms are immaterial to the quotient. -/
def classesResize (n : ℕ) : Classes.{u,v} n ≃ Classes.{u',v'} n := by
  refine quotientEquivOfCover _ _ resize ?_ ?_
  · intro P Q
    obtain ⟨E⟩ := resize_equivalent.{u',v'} P
    obtain ⟨F⟩ := resize_equivalent.{u',v'} Q
    exact ⟨fun ⟨L⟩ => ⟨E.trans (L.trans F.symm)⟩,
      fun ⟨L⟩ => ⟨E.symm.trans (L.trans F)⟩⟩
  · intro P
    obtain ⟨E⟩ := resize_equivalent.{u,v} P
    obtain ⟨F⟩ := resize_equivalent.{u',v'} (resize.{u,v} P)
    exact ⟨resize.{u,v} P,⟨F.trans E⟩⟩

end Nondegenerate
end CatLib.BraidedRankModel
