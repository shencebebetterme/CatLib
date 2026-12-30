/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:29:56 +08:00
-/
import CatLib.FusionCategory.Grothendieck.ModularFiber
import CatLib.FusionCategory.Grothendieck.ModularChoices
import CatLib.Classification.Modular.RankClasses

/-! # Fibers of forgetful maps with and without a marking -/

noncomputable section
open CatLib CatLib.FusionTable CategoryTheory
attribute [local instance] BraidedFusionCategory.ofExisting Abelian.hasFiniteBiproducts
universe u v w

variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

-- The action on lifts only uses the stabilizer of the marked base point.
example (P : Realization.{u,v,w} k h) (b : BraidedCategory P.C) :
    P.braidingOrbits (Quotient.mk _ ⟨Quotient.mk _ (P.withBraiding b),rfl⟩) =
      Quotient.mk P.braidingSetoid b := by simp

-- A braided category with trivial label image admits no nontrivial
-- identifications among ribbons, even when the action is not faithful.
example (P : BraidedRealization.{u,v,w} k h) (triv : P.labelHom.range = ⊥)
    (r s : RibbonStructure P.C) (e : P.ribbonChoiceSetoid.r r s) : r = s := by
  obtain ⟨σ,hσ,m⟩ := (P.ribbonChoice_iff r s).mp e
  rw [triv,Subgroup.mem_bot] at hσ
  subst σ
  apply RibbonStructure.eq_of_twistScalar (k := k)
  intro i
  obtain ⟨j,rfl⟩ := P.labels.surjective i
  exact m j

-- The complex specialization is the existing forgetful map on rank classes.
example :
    (RibbonRealization.modularSquare.{u,v} ℂ h).lower =
      RibbonRealization.forgetModularRibbon.{u,v} h := rfl

example (P : BraidedRealization.Nondegenerate.{u,v} h) :
    Quotient P.val.ribbonChoiceSetoid ≃
      {q // RibbonRealization.forgetModularRibbon h q =
        Quotient.mk (BraidedRealization.nondegenerateSetoid h) P} :=
  P.val.ribbonClassesOverNondegenerate P.property

-- The two group inclusions are independent inputs to equality.
example [CharZero k] (P : RibbonRealization.{u,v,w} k h) (m : P.ribbon.IsModular k)
    (a : ∀ x : BraidedAutEquivClass k P.C, x • P.ribbon = P.ribbon)
    (b : ∀ e : ModularDataEquiv k P.ribbon P.ribbon, e.Lifts) :
    P.toBraidedRealization.labelHom.range = (P.dataLabelHom m).range :=
  (P.label_ranges_eq_iff m).mpr ⟨a,b⟩

#print axioms IsOrbitProjection.Square.fiberProjection
#print axioms IsOrbitProjection.Square.jointFiberEquivCosets
#print axioms IsOrbitProjection.Square.bijective_onFiber_iff
#print axioms Realization.braidingOrbits
#print axioms BraidedRealization.ribbonFiberEquiv
#print axioms BraidedRealization.ribbonChoice_iff
#print axioms BraidedRealization.card_ribbonChoice_class
#print axioms BraidedRealization.modularFiberEquiv
#print axioms BraidedRealization.ribbonClassesOverNondegenerate
#print axioms RibbonRealization.index_ribbon_of_modular
#print axioms RibbonRealization.index_autoToData
#print axioms RibbonRealization.label_ranges_eq_iff
