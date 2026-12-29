/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:15:43 +08:00
-/
module

public import CatLib.Classification.Modular.PrimeModelClasses
public import CatLib.Classification.Modular.RelabelClasses
public import CatLib.Models.SlTwo.EvenClasses

/-! # The odd adjoint SU(2) entries of the low-rank catalog

The rank three, four and five entries are identified with the integral
sectors at levels five, seven and nine. Their prime modular models exhaust
every tensor and braided class of the fusion rule.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeModularRule
open CategoryTheory FusionTable SlTwo SU2
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

theorem adjointFive_even : Relabels (entry .adjointFive).table (evenTable 5) :=
  adjointFive_labels.trans (relabels_reindex _ (ModularData.evenLabels 2))

theorem adjointSeven_even : Relabels (entry .adjointSeven).table (evenTable 7) :=
  adjointSeven_labels.trans (relabels_reindex _ (ModularData.evenLabels 3))

theorem adjointNine_even : Relabels (entry .adjointNine).table (evenTable 9) :=
  adjointNine_labels.trans (relabels_reindex _ (ModularData.evenLabels 4))

variable {a : PrimeModularRule} {ℓ : ℕ} (e : Relabels a.entry.table (evenTable ℓ))
    (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)

include e odd pos in
theorem adjoint_ribbon (P : BraidedRealization ℂ a.entry.laws) : Nonempty (RibbonStructure P.C) := by
  let R := P.relabel (evenTable_laws ℓ) e
  obtain ⟨r,_⟩ := even_unique_ribbon odd pos R.labels R.table_eq
  exact ⟨r⟩

namespace Model

/-- Any ribbon on the indicated fusion rule belongs to the prime catalog. -/
def ofAdjoint (P : RibbonRealization.{1,0,0} ℂ (evenTable_laws ℓ)) : Model a where
  toRibbonRealization := P.relabel a.entry.laws e.symm
  prime := even_isPrimeModular odd pos P.labels P.table_eq P.ribbon

/-- No tensor classes of the rule are lost by passing to prime models. -/
def adjointTensorClasses :
    Quotient (tensorSetoid a) ≃ Quotient (Realization.tensorSetoid.{1,0,0} ℂ (evenTable_laws ℓ)) := by
  apply quotientEquivOfCover _ _ (fun P => P.toRealization.relabel (evenTable_laws ℓ) e)
    (fun _ _ => Iff.rfl)
  intro Q
  obtain ⟨σ,h⟩ := even_tensor_model odd pos Q.labels Q.table_eq
  exact ⟨ofAdjoint e odd pos (evenModel ℓ σ),(Realization.tensorSetoid_iff _ _).mpr h.symm⟩

/-- The same assertion holds for braided equivalence without specifying a twist. -/
def adjointBraidedClasses :
    Quotient (braidedSetoid a) ≃
      Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ (evenTable_laws ℓ)) := by
  apply quotientEquivOfCover _ _ (fun P => P.toBraidedRealization.relabel (evenTable_laws ℓ) e)
    (fun _ _ => Iff.rfl)
  intro Q
  obtain ⟨r,_⟩ := even_unique_ribbon odd pos Q.labels Q.table_eq
  exact ⟨ofAdjoint e odd pos ⟨Q,r⟩,(BraidedRealization.braidedSetoid ℂ _).refl Q⟩

def adjointRibbonClasses :
    Quotient (ribbonSetoid a) ≃
      Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ (evenTable_laws ℓ)) :=
  quotientEquivOfCover _ _ (fun P => P.toRibbonRealization.relabel (evenTable_laws ℓ) e)
    (fun _ _ => Iff.rfl)
    (fun Q => ⟨ofAdjoint e odd pos Q,(RibbonRealization.ribbonSetoid ℂ _).refl Q⟩)

def adjointTensorParameters :
    Quotient (tensorSetoid a) ≃ {t : ℂ // ∃ z : ℂ, IsPrimitiveRoot z (ℓ+2) ∧ t = -z - z⁻¹} :=
  (adjointTensorClasses e odd pos).trans (even_tensor_classes odd pos).classesEquiv

def adjointBraidedParameters :
    Quotient (braidedSetoid a) ≃ {z : ℂ // IsPrimitiveRoot z (ℓ+2)} :=
  (adjointBraidedClasses e odd pos).trans (even_braided_classes odd pos).classesEquiv

def adjointRibbonParameters :
    Quotient (ribbonSetoid a) ≃ {z : ℂ // IsPrimitiveRoot z (ℓ+2)} :=
  (adjointRibbonClasses e odd pos).trans (even_ribbon_classes odd pos).classesEquiv

include e odd pos in
theorem adjoint_counts :
    Nat.card (Quotient (tensorSetoid a)) = (ℓ+2).totient / 2 ∧
    Nat.card (Quotient (braidedSetoid a)) = (ℓ+2).totient ∧
    Nat.card (Quotient (ribbonSetoid a)) = (ℓ+2).totient :=
  ⟨(Nat.card_congr (adjointTensorClasses e odd pos)).trans (even_tensor_count odd pos),
    (Nat.card_congr (adjointBraidedClasses e odd pos)).trans (even_braided_count odd pos),
    (Nat.card_congr (adjointRibbonClasses e odd pos)).trans (even_ribbon_count odd pos)⟩

end Model

include e odd pos in
theorem adjoint_counts :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} a.entry.laws)) = (ℓ+2).totient ∧
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} a.entry.laws)) = (ℓ+2).totient :=
  ⟨(Nat.card_congr (BraidedRealization.nondegenerateClassesRelabel _ _ e)).trans
      (even_nondegenerate_count odd pos),
    (Nat.card_congr (RibbonRealization.modularClassesRelabel _ _ e)).trans
      (even_modular_count odd pos)⟩

theorem adjointFive_counts :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} (entry .adjointFive).laws)) = 6 ∧
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} (entry .adjointFive).laws)) = 6 := by
  rw [← show (5+2 : ℕ).totient = 6 by decide +kernel]
  exact adjoint_counts adjointFive_even (by decide) (by decide)

theorem adjointSeven_counts :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} (entry .adjointSeven).laws)) = 6 ∧
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} (entry .adjointSeven).laws)) = 6 := by
  rw [← show (7+2 : ℕ).totient = 6 by decide +kernel]
  exact adjoint_counts adjointSeven_even (by decide) (by decide)

theorem adjointNine_counts :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} (entry .adjointNine).laws)) = 10 ∧
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} (entry .adjointNine).laws)) = 10 := by
  rw [← show (9+2 : ℕ).totient = 10 by decide +kernel]
  exact adjoint_counts adjointNine_even (by decide) (by decide)

end CatLib.PrimeModularRule
