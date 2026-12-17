/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:19:53 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.NoncompleteObstruction
public import CatLib.FusionCategory.GoodReduction.PointedRecovery
public import CatLib.FusionCategory.GoodReduction.Recoupling

/-! # Counterexample to lifting over an arbitrary local base

The order-three example over 𝔽₇ has no split integral lift over ℤ₍₇₎.
The obstruction applies to every recoupling presentation, regardless of
the indexing of the simple objects, the multiplicity bases, or the
linear tensor equivalence used to identify its reduction.
-/

@[expose] public section
noncomputable section
namespace CatLib.LiftingExample
open CategoryTheory FusionMultiplicity FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M] {N : Rules I M}

/-- Even a lift of the associator alone is impossible. -/
theorem no_recoupling_lift (A : N.Recoupling Base) :
    ¬ ∃ e : (A.map reduction).Space ≌ CategoryModel,
      e.functor.Linear Residue ∧ Nonempty e.functor.Monoidal := by
  rintro ⟨e,lin,⟨mon⟩⟩
  let s := PointedSlots.ofEquivalence (hω := carry_cocycle) e
  apply no_cocycle_lift _ (s.cocycle A)
  have eq : (fun a b c => Units.map reduction.toMonoidHom (s.associator A a b c)) =
      s.associator (A.map reduction) := by
    funext a b c
    exact (s.associator_map A reduction a b c).symm
  rw [eq]
  exact PointedSlots.recover e

theorem no_rigid_lift (A : N.RigidForm Base) :
    ¬ ∃ e : (A.map reduction).Space ≌ CategoryModel,
      e.functor.Linear Residue ∧ Nonempty e.functor.Monoidal :=
  no_recoupling_lift A.data

/-- Negation of the existence conclusion of EGNO 9.16.1 with only the
local ring hypothesis. The comparison is allowed to be any equivalence
of linear tensor categories. -/
theorem counterexample :
    IsSplit Residue CategoryModel ∧ categoricalDimOfIso Residue doubleDualIso ≠ 0 ∧
    ¬ ∃ (P : RecouplingPresentation Residue CategoryModel) (A : P.rules.RigidForm Base),
      A.map reduction = P.form := by
  refine ⟨split,dimension_ne_zero,?_⟩
  rintro ⟨P,A,h⟩
  apply no_rigid_lift A
  rw [h]
  exact ⟨P.equiv,P.linear,⟨P.monoidal⟩⟩

end CatLib.LiftingExample
