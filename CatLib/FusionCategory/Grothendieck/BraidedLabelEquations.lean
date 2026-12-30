/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:02:40 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.LabelEquations
public import CatLib.FusionCategory.Deformation.BraidedTensoratorIdeal
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided equivalence with a prescribed unit-preserving bijection of simples -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory DavydovYetter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]

namespace LinearBraidedEquivalence

/-- A braided structure on a linear equivalence gives a packaged equivalence. -/
def ofStructure (k : Type*) [Field k] {A B : Type*} [Category* A] [Category* B]
    [FusionCategory k A] [FusionCategory k B] [BraidedCategory A] [BraidedCategory B]
    (E : A ≌ B) [E.functor.Linear k] (b : E.functor.Braided) :
    LinearBraidedEquivalence k A B where
  equiv := E
  braided := b
  additive := E.functor.additive_of_preserves_binary_products

/-- Transfer a braided lift to any linear equivalence with the same labels.
The resulting lift is in the same monoidal isomorphism class. -/
theorem transfer_labels (L : LinearBraidedEquivalence k C D)
    (E : C ≌ D) [E.functor.Linear k]
    (h : SimpleClass.equivOfEquivalence L.equiv = SimpleClass.equivOfEquivalence E) :
    ∃ b : E.functor.Braided, L.Isomorphic (ofStructure k E b) := by
  let i := SimpleClass.isoOfLabels (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) L.equiv E h
  let : E.functor.Monoidal := Functor.Monoidal.transport i
  let m : i.hom.IsMonoidal := (Compatible.transport L.braided.toMonoidal i).isMonoidal
  exact ⟨{ braided := (Functor.LaxBraided.ofNatIso i).braided }, i, m⟩

end LinearBraidedEquivalence

namespace SimpleClass
variable (k) (e : SimpleClass C ≃ SimpleClass D) (E : C ≌ D) [E.functor.Linear k]

/-- The ideal of braided tensorator equations for an arbitrary equivalence. -/
def braidedIdeal (E : C ≌ D) :=
  letI := E.functor.additive_of_preserves_binary_products
  letI := finite_twoCochain k E.functor
  letI := finite_inverseTwoCochain k E.functor
  braidedTensoratorIdeal k E.functor

/-- The ideal on the linear model determined by the simple labels. -/
def braidedLiftIdeal := braidedIdeal k (linearModel k e)

/-- Adding the crossing equations enlarges the ideal in the same ring. -/
theorem tensorLiftIdeal_le_braided :
    tensorLiftIdeal k e ≤ braidedLiftIdeal k e := by
  let F := (linearModel k e).functor
  let := F.additive_of_preserves_binary_products
  let := finite_twoCochain k F
  let := finite_inverseTwoCochain k F
  change monoidalTensoratorIdeal k F ≤ braidedTensoratorIdeal k F
  rw [braidedTensoratorIdeal_eq]
  exact le_sup_left

variable (a : equivOfEquivalence E = e)
include a

/-- A braided equivalence inducing the given labels exists exactly when
the chosen linear model can be endowed with a braided structure. -/
theorem braidedLift_iff :
    (∃ L : LinearBraidedEquivalence k C D, equivOfEquivalence L.equiv = e) ↔
      Nonempty E.functor.Braided := by
  constructor
  · rintro ⟨L,h⟩
    exact (L.transfer_labels E (h.trans a.symm)).nonempty
  · rintro ⟨b⟩
    exact ⟨.ofStructure k E b,a⟩

theorem braidedLift_iff_proper (hu : e (fusionUnitClass k) = fusionUnitClass k) :
    (∃ L : LinearBraidedEquivalence k C D, equivOfEquivalence L.equiv = e) ↔
      braidedIdeal k E ≠ ⊤ := by
  let := E.functor.additive_of_preserves_binary_products
  let := finite_twoCochain k E.functor
  let := finite_inverseTwoCochain k E.functor
  exact (braidedLift_iff k e E a).trans
    (exists_braided_iff_proper k E.functor (unit_image k e E a hu))

end SimpleClass
end CatLib
