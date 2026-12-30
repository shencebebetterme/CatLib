/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:09:04 +08:00
-/
module

import CatLib.Modular.ActionCoprime
import CatLib.Modular.ActionEquations
import CatLib.Modular.LiftCoordinates
import CatLib.Modular.DatumLifts
import CatLib.Modular.JointChannels
import CatLib.FusionCategory.Grothendieck.MarkingEquations

/-! # Modular realization, obstruction and action interfaces -/

noncomputable section
namespace CatLib.Tests.ModularLifts
open CategoryTheory ModularDataEquiv
universe u v

variable {k : Type*} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
  {A : Type*} [Category* A] [BraidedFusionCategory k A]
  {I : Type*} [Fintype I] [DecidableEq I] {D : ModularDatum k I}

-- Recover the full categorification and all its choices from a marking.
example (e : I ≃ SimpleClass C) (pass : D.MarkingConditions e) :
    ∃! Q : D.Categorification C, Q.indices = e := by
  refine ⟨pass.categorification, rfl, fun Q h => ?_⟩
  exact ModularDatum.Categorification.ext_indices h

-- No choice of tensorator can correct an integral mismatch.
example (Q : D.Categorification C) (R : D.Categorification A) {σ : D.symmetries}
    (h : σ ∉ D.integralSymmetries) : ¬ (Q.compareBy R σ).Lifts := by
  rw [ModularDataEquiv.lifts_iff_liftIdeal, Q.liftIdeal_eq_top_of_not_integral R h]
  exact not_not.mpr rfl

-- Composition of independently chosen solutions respects the coset criterion.
example (Q : D.Categorification C) (R : D.Categorification A) {σ δ : D.symmetries}
    (a : (Q.compareBy R σ).Lifts) (b : (Q.compareBy R δ).Lifts) :
    δ * σ⁻¹ ∈ R.autoToSymmetries.range :=
  (Q.proper_iff_coset R ((Q.compareBy R σ).lifts_iff_liftIdeal.mp a) δ).mp
    ((Q.compareBy R δ).lifts_iff_liftIdeal.mp b)

variable {r : RibbonStructure C} {G : Type (max u v)} [Group G]
  {ρ : G →* ModularDataEquiv k r r}

-- The coordinate basis is available without an extra finiteness assumption
-- on the categories or a characteristic-zero hypothesis.
open DavydovYetter in
example {s : RibbonStructure A} (e : ModularDataEquiv k r s) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k (BraidedTests e.linearEquivalence.functor)),
      e.Lifts ↔ Ideal.span (Set.range (SimpleClass.braidedEquations k e.linearEquivalence b)) ≠ ⊤ := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  have := finite_braidedTests k e.linearEquivalence.functor
  exact ⟨_, Module.finBasis k _, e.lifts_iff_coordinates _ e.linearEquivalence_labels _⟩

-- Vanishing must be tested somewhere on the space of splittings.
example (h : Pointwise ρ) :
    ActionLifts ρ ↔ ∃ τ : ClassLift ρ, actionObstruction₃ h τ = 0 :=
  actionLifts_iff_classLift.trans
    (exists_congr fun τ => (actionObstruction₃_eq_zero_iff h τ).symm)

-- In the fibre description the first coordinate is the original splitting.
example (h : Pointwise ρ) (x : CoherentClasses ρ) :
    ((coherentClassesEquiv h (actionOrigin h) x).1).val = x.1 := rfl

-- With this coprimality condition the generator equations are sufficient.
example [Finite G] (cop : Nat.Coprime (Nat.card G) (Nat.card (TensorIdentityAut C)))
    (S : Set G) (span : Subgroup.closure S = ⊤) :
    ActionLifts ρ ↔ ∃ x : ∀ g, (ρ g).Solutions,
      ∀ g ∈ insert 1 S, ∀ h, productIdeal ρ x g h ≠ ⊤ :=
  (actionLifts_iff_class_of_coprime ρ cop).trans
    (classLift_iff_equations.trans (exists_congr fun x => productIdeals_iff_generators ρ x S span))

-- For a fixed multiplication law the coprime argument only uses the order
-- of the tensor automorphisms of the identity.
example [Finite G] (cop : Nat.Coprime (Nat.card G) (Nat.card (TensorIdentityAut C)))
    (x y : CoherentClasses ρ) : x = y ↔ x.1 = y.1 :=
  (coherentEquivOfCoprime ρ cop).injective.eq_iff.symm

end CatLib.Tests.ModularLifts

#print axioms CatLib.ModularDatum.categorification_iff_channels
#print axioms CatLib.ModularDatum.Categorification.equivalent_iff_proper
#print axioms CatLib.FusionTable.RibbonRealization.ribbon_iff_proper
#print axioms CatLib.ModularDataEquiv.lifts_iff_on_simples
#print axioms CatLib.ModularDataEquiv.lifts_iff_coordinates
#print axioms CatLib.ModularDataEquiv.actionLifts_iff_equations
#print axioms CatLib.ModularDataEquiv.classLiftOfSolutions_eq_iff
#print axioms CatLib.ModularDataEquiv.actionLifts_iff_zero_mem
#print axioms CatLib.ModularDataEquiv.coherentClassesEquiv
