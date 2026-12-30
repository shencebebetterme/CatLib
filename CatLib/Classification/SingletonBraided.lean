/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:05:30 +08:00
-/
module

public import CatLib.Classification.BraidedModels
public import CatLib.Classification.UniqueBraidable

/-! # Descent of one braided class to all tensor realizations

If a fusion table has one braided class and every tensor realization
admits a braiding, forgetting the braiding is bijective. This also
counts the choices on any fixed tensor realization up to its tensor
autoequivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.BraidedModels
open CategoryTheory
universe u v w

variable {k : Type w} [Field k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual} {I : Type*} [Subsingleton I]
    {P : I → RibbonRealization.{u,v,w} k h} (M : BraidedModels P)
    (supply : ∀ Q : Realization.{u,v,w} k h, Nonempty (BraidedCategory Q.C))
include M supply

theorem forgetBraiding_bijective :
    Function.Bijective (BraidedRealization.forgetBraiding.{u,v} k h) := by
  refine ⟨fun _ _ _ => M.braidedClasses.injective (Subsingleton.elim _ _),?_⟩
  intro x
  obtain ⟨Q,rfl⟩ := Quotient.exists_rep x
  obtain ⟨b⟩ := supply Q
  exact ⟨Quotient.mk _ (Q.withBraiding b),rfl⟩

def tensorClasses : Quotient (Realization.tensorSetoid.{u,v} k h) ≃ I :=
  (Equiv.ofBijective _ (M.forgetBraiding_bijective supply)).symm.trans M.braidedClasses

theorem only_braidable (x : Quotient (Realization.tensorSetoid.{u,v} k h)) :
    OnlyBraidable x :=
  fun _ => (M.tensorClasses supply).injective (Subsingleton.elim _ _)

theorem card_braidings (Q : Realization.{u,v} k h) :
    Nat.card (Quotient Q.braidingSetoid) = Nat.card I := by
  rw [(M.only_braidable supply (Quotient.mk _ Q)).card_braidings M.card_braided Q,ite_eq_left rfl]

theorem card_ribbon_choices [IsAlgClosed k] (a : t.DiagonalSupport)
    (Q : Realization.{u,v} k h) :
    Nat.card (Quotient Q.ribbonChoiceSetoid) = Nat.card I := by
  rw [(M.only_braidable supply (Quotient.mk _ Q)).card_ribbon_choices (M.card_ribbon a) Q,
    ite_eq_left rfl]

end CatLib.FusionTable.BraidedModels
