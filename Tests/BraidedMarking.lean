/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:33:17 +08:00
-/
module

import CatLib.FusionCategory.Grothendieck.MarkingData
import CatLib.FusionCategory.Grothendieck.UnitaryMarkedComparison
import CatLib.Classification.Modular.MarkedOrbit

/-! # Marked braided, ribbon and modular realizations over one fusion table -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionTable MulAction
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
universe u v w

variable (k : Type w) [Field k] [IsAlgClosed k]
    {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

open BraidedRealization in
example (x y : Quotient (markedSetoid.{u,v} k h)) :
    forgetMarking k h x = forgetMarking k h y ↔ ∃ g : t.automorphisms, g • x = y :=
  (markingProjection k h).eq_iff x y

open RibbonRealization in
example (P Q : RibbonRealization.{u,v,w} k h) (g : t.automorphisms) :
    g • Quotient.mk (markedSetoid k h) P = Quotient.mk _ Q ↔
      ∃ E : LinearBraidedEquivalence k P.C Q.C,
        TensorCategory.PreservesTwist E.equiv.functor P.ribbon.θ Q.ribbon.θ ∧
        ∀ i, SimpleClass.equivOfEquivalence E.equiv (P.labels i) = Q.labels (g.val i) :=
  (smul_mk_eq_iff_carries k h P Q g).trans (P.carries_iff_labels Q g)

open RibbonRealization in
example (x : Quotient (markedSetoid.{u,v} k h)) :
    Nat.card {a // forgetMarking k h a = forgetMarking k h x} =
      (stabilizer t.automorphisms x).relIndex (stabilizer t.automorphisms (forgetMarkedRibbon k h x)) *
        Nat.card {b // BraidedRealization.forgetMarking k h b =
          BraidedRealization.forgetMarking k h (forgetMarkedRibbon k h x)} :=
  (markingProjection k h).card_fiber_eq_relIndex_mul (BraidedRealization.markingProjection k h)
    (forgetMarkedRibbon k h) (forgetMarkedRibbon_smul k h) x

open RibbonRealization in
example (x : Quotient (modularMarkings.{u,v} k h).marked) :
    {y // (modularMarkings k h).forget y = (modularMarkings k h).forget x} ≃
      orbit t.automorphisms x :=
  (modularMarkings k h).projection.fiberEquivOrbit x

open RibbonRealization in
example [CharZero k] (P : RibbonRealization.{u,v,w} k h) (m : P.ribbon.IsModular k)
    (e : ModularDataEquiv k P.ribbon P.ribbon) :
    P.dataLabelHom m e ∈ stabilizer t.automorphisms
      (Quotient.mk (modularMarkings k h).marked ⟨P,m⟩) ↔ e.Lifts :=
  P.dataLabelHom_mem_stabilizer_iff m e

open RibbonRealization in
example :
    orbitRel.Quotient t.automorphisms (Quotient (modularMarkings.{u,v} ℂ h).marked) ≃
      Quotient (modularSetoid.{u,v} h) :=
  (modularMarkings ℂ h).projection.orbitsEquiv

open BraidedRealization in
example (x : Quotient (nondegenerateSetoid.{u,v} h)) :
    Finite {y // (nondegenerateMarkings ℂ h).forget y = x} :=
  (nondegenerateMarkings ℂ h).projection.finite_fiber x

example (P Q : UnitaryRibbonRealization h) :
    P.MarkedEquivalent Q ↔ P.toRibbonRealization.Carries Q.toRibbonRealization 1 :=
  P.markedEquivalent_iff_carries Q

#print axioms IsOrbitProjection.card_fiber_eq_relIndex_mul
#print axioms MarkingFamily.projection
#print axioms BraidedRealization.labelHom_range
#print axioms RibbonRealization.labelHom_range
#print axioms RibbonRealization.carries_iff_labels
#print axioms RibbonRealization.dataLabelHom_injective
#print axioms RibbonRealization.labelHom_range_eq_inf_data
#print axioms RibbonRealization.modular_stabilizer_eq_image
#print axioms RibbonRealization.ribbonOrbit_forget_iff
#print axioms UnitaryRibbonRealization.carries_iff_braided
