/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:09:43 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationClasses

/-! # Forgetting structure on the classes of realizations of a fusion ring

Both maps act on the actual categories and their equivalences. They also
retain the given identification of the Grothendieck ring before passage
to equivalence classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory
universe u v w

variable (k : Type w) [Field k] {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

/-- The tensor class of a braided realization. -/
def BraidedRealization.forgetBraiding :
    Quotient (BraidedRealization.braidedSetoid.{u,v} k h) →
      Quotient (Realization.tensorSetoid.{u,v} k h) :=
  Quotient.map toRealization fun P Q e =>
    (Realization.tensorSetoid_iff P.toRealization Q.toRealization).mpr
      (((BraidedRealization.braidedSetoid_iff P Q).mp e).isTensorEquivalent)

/-- The braided class of a ribbon realization. -/
def RibbonRealization.forgetRibbon :
    Quotient (RibbonRealization.ribbonSetoid.{u,v} k h) →
      Quotient (BraidedRealization.braidedSetoid.{u,v} k h) :=
  Quotient.map toBraidedRealization (fun _ _ ⟨E,_⟩ => ⟨E⟩)

@[simp] theorem BraidedRealization.forgetBraiding_mk (P : BraidedRealization.{u,v} k h) :
    forgetBraiding k h (Quotient.mk _ P) = Quotient.mk _ P.toRealization := rfl

@[simp] theorem RibbonRealization.forgetRibbon_mk (P : RibbonRealization.{u,v} k h) :
    forgetRibbon k h (Quotient.mk _ P) = Quotient.mk _ P.toBraidedRealization := rfl

end CatLib.FusionTable
