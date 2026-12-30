/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:50:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleTransport
public import CatLib.FusionCategory.Grothendieck.UnitaryRibbonRealization
public import CatLib.CategoryTheory.Linear.BraidedGenerators
public import CatLib.Modular.DataEquiv

/-! # Marked unitary representatives in arbitrary universes

A graded Hilbert model upgrades to a comparison on the prescribed simple
classes. After resizing, pull the braiding back along that very comparison.
For a positive ribbon the comparison necessarily preserves the twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory FusionCenter TensorCategory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
universe u v

variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}

/-- The tensor equivalence of a graded Hilbert model, resized with its marking. -/
theorem Realization.marked_unitary (P : Realization ℂ h) (V : UnitaryModel P.C) :
    ∃ (Q : UnitaryRealization.{u,v} h) (E : Q.C ≌ P.C) (_ : E.functor.Monoidal)
      (_ : E.functor.Additive) (_ : E.functor.Linear ℂ),
      ∀ i, SimpleClass.equivOfEquivalence E (Q.labels i) = P.labels i := by
  let U := h.unitaryRealization P.identification V
  obtain ⟨Q,e,m,w,labels⟩ := U.exists_resize.{u,v}
  let := w.1
  let := w.2.1
  let f : U.C ≌ P.C := V.tensorEquivalence
  let : f.functor.Additive := inferInstanceAs V.tensorEquivalence.functor.Additive
  let : f.functor.Linear ℂ := inferInstanceAs (V.tensorEquivalence.functor.Linear ℂ)
  let : f.functor.Monoidal := inferInstanceAs V.tensorEquivalence.functor.Monoidal
  let E := e.trans f
  refine ⟨Q,E,inferInstanceAs (e.functor ⋙ f.functor).Monoidal,
    inferInstanceAs (e.functor ⋙ f.functor).Additive,
    inferInstanceAs ((e.functor ⋙ f.functor).Linear ℂ),fun i => ?_⟩
  dsimp only [E]
  rw [SimpleClass.equivOfEquivalence_trans, labels]
  exact (SimpleClass.equivOfEquivalence V.tensorEquivalence).apply_symm_apply _

/-- No nondegeneracy or ribbon assumption is needed for the braiding. -/
theorem BraidedRealization.marked_unitary (P : BraidedRealization ℂ h)
    (V : UnitaryModel P.C) :
    ∃ (Q : UnitaryBraidedRealization.{u,v} h) (E : LinearBraidedEquivalence ℂ Q.C P.C),
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i := by
  obtain ⟨Q,E,m,a,l,labels⟩ := P.toRealization.marked_unitary.{u,v} V
  let b := BraidedCategory.ofFullyFaithful E.functor
  let R : UnitaryBraidedRealization.{u,v} h := .mk Q (braiding := b)
  let A : LinearBraidedEquivalence ℂ R.C P.C :=
    { equiv := E, additive := a, linear := l, braided := TensorGenerators.pullBraided E.functor }
  exact ⟨R,A,labels⟩

attribute [local instance] BraidedFusionCategory.ofExisting

/-- A positive ribbon transports to the unique unitary one. -/
theorem RibbonRealization.marked_unitary (P : RibbonRealization ℂ h)
    (V : UnitaryModel P.C) (p : PositiveRibbon P.ribbon) :
    ∃ (Q : UnitaryRibbonRealization.{u,v} h) (E : LinearBraidedEquivalence ℂ Q.C P.C),
      PreservesTwist E.equiv.functor Q.ribbon.θ P.ribbon.θ ∧
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i := by
  obtain ⟨Q,E,labels⟩ := P.toBraidedRealization.marked_unitary.{u,v} V
  exact ⟨Q.canonical,E,Q.canonical.positive.map_app p _ E.equiv.fullyFaithfulFunctor,labels⟩

/-- Nondegeneracy is inherited by the same marked comparison. -/
theorem RibbonRealization.marked_modular (P : RibbonRealization ℂ h)
    (V : UnitaryModel P.C) (p : PositiveRibbon P.ribbon) (m : P.ribbon.IsModular ℂ) :
    ∃ (Q : UnitaryModularRealization.{u,v} h) (E : LinearBraidedEquivalence ℂ Q.C P.C),
      PreservesTwist E.equiv.functor Q.ribbon.θ P.ribbon.θ ∧
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i := by
  obtain ⟨Q,E,w,labels⟩ := P.marked_unitary.{u,v} V p
  let A := ModularDataEquiv.ofPreservesTwist ℂ Q.ribbon P.ribbon E w
  exact ⟨Q.withModular (A.toSMatrixEquiv.modular_iff.mpr m),E,w,labels⟩

/-- A marking creates no extra obstruction for a unitary braiding. -/
theorem BraidedRealization.marked_unitary_iff (P : BraidedRealization ℂ h) :
    (∃ (Q : UnitaryBraidedRealization.{u,v} h) (E : LinearBraidedEquivalence ℂ Q.C P.C),
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i) ↔
      Nonempty (UnitaryModel P.C) := by
  constructor
  · rintro ⟨Q,E,_⟩
    exact UnitaryModel.of_tensor_equivalence
      ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩).isTensorEquivalent
  rintro ⟨V⟩
  exact P.marked_unitary V

/-- The only additional condition for a prescribed ribbon is positivity. -/
theorem RibbonRealization.marked_unitary_iff (P : RibbonRealization ℂ h) :
    (∃ (Q : UnitaryRibbonRealization.{u,v} h) (E : LinearBraidedEquivalence ℂ Q.C P.C),
      PreservesTwist E.equiv.functor Q.ribbon.θ P.ribbon.θ ∧
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i) ↔
      Nonempty (UnitaryModel P.C) ∧ PositiveRibbon P.ribbon := by
  constructor
  · rintro ⟨Q,E,w,labels⟩
    exact ⟨(P.toBraidedRealization.marked_unitary_iff.{u,v}).mp
      ⟨Q.toUnitaryBraidedRealization,E,labels⟩,
      (ModularDataEquiv.ofPreservesTwist ℂ Q.ribbon P.ribbon E w).positive Q.positive⟩
  rintro ⟨⟨V⟩,p⟩
  exact P.marked_unitary V p

/-- Criterion for a unitary modular presentation in any two universes. -/
theorem RibbonRealization.marked_modular_iff (P : RibbonRealization ℂ h) :
    (∃ (Q : UnitaryModularRealization.{u,v} h) (E : LinearBraidedEquivalence ℂ Q.C P.C),
      PreservesTwist E.equiv.functor Q.ribbon.θ P.ribbon.θ ∧
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i) ↔
      Nonempty (UnitaryModel P.C) ∧ PositiveRibbon P.ribbon ∧ P.ribbon.IsModular ℂ := by
  constructor
  · rintro ⟨Q,E,w,labels⟩
    obtain ⟨m,p⟩ := P.marked_unitary_iff.{u,v}.mp ⟨Q.toUnitaryRibbonRealization,E,w,labels⟩
    exact ⟨m,p,(ModularDataEquiv.ofPreservesTwist ℂ Q.ribbon P.ribbon E w).modular_iff.mp
      Q.modular⟩
  rintro ⟨⟨V⟩,p,m⟩
  exact P.marked_modular V p m

end CatLib.FusionTable
