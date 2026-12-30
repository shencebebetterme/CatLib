/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:59:25 +08:00
-/
module

public import CatLib.Classification.Modular.RankClasses

/-! # Empty modular and nondegenerate families

Ocneanu finiteness makes a zero cardinality equivalent to absence of
realizations. Forgetting a modular twist therefore also transports
absence from the nondegenerate family to the modular one, without
requiring a ribbon structure on every braided realization.
-/

@[expose] public section
namespace CatLib.FusionTable
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v

variable {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}

/-- Vanishing of the nondegenerate count detects degeneracy of every
realization, in the specified pair of universes. -/
theorem BraidedRealization.card_nondegenerate_eq_zero_iff :
    Nat.card (Quotient (nondegenerateSetoid.{u,v} h)) = 0 ↔
      ∀ P : BraidedRealization.{u,v} ℂ h, ¬ IsMugerNondegenerate P.C := by
  let := finite_nondegenerate.{u,v} h
  rw [Finite.card_eq_zero_iff]
  constructor
  · exact fun e P nd => e.false (Quotient.mk _ ⟨P,nd⟩)
  · intro d
    let : IsEmpty (Nondegenerate.{u,v} h) := ⟨fun P => d P.val P.property⟩
    infer_instance

/-- No modular realization can lie over an empty nondegenerate family. -/
theorem RibbonRealization.no_modular_of_no_nondegenerate
    (empty : IsEmpty (BraidedRealization.Nondegenerate.{u,v} h)) :
    IsEmpty (Modular.{u,v} h) := by
  let e : IsEmpty (Quotient (BraidedRealization.nondegenerateSetoid.{u,v} h)) :=
    inferInstance
  exact ⟨fun P => e.false (forgetModularRibbon h (Quotient.mk _ P))⟩

/-- Zero nondegenerate classes force zero modular classes. -/
theorem RibbonRealization.card_modular_eq_zero
    (zero : Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{u,v} h)) = 0) :
    Nat.card (Quotient (modularSetoid.{u,v} h)) = 0 := by
  have d := BraidedRealization.card_nondegenerate_eq_zero_iff.mp zero
  let := no_modular_of_no_nondegenerate.{u,v}
    (h := h) ⟨fun P => d P.val P.property⟩
  exact Nat.card_of_isEmpty

end CatLib.FusionTable
