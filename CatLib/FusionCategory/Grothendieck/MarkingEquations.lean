/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:08:11 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.BraidedLabelEquations
public import CatLib.FusionCategory.Grothendieck.MarkingData
public import CatLib.Modular.LiftEquations

/-! # Equations for equivalences of fusion-table realizations

The table supplies the possible changes of labels, including preservation
of the tensor unit. Tensor and braided equivalence can be tested by ideals
on the same finite-dimensional spaces for each permutation. For ribbons
one further checks equality of the simple twists. None of these tests
requires nondegeneracy.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v w u' v'

variable {k : Type w} [Field k] [IsAlgClosed k]
    {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}

namespace Realization
variable (P : Realization.{u,v,w} k h) (Q : Realization.{u',v',w} k h)

/-- Send the label `i` of the first marking to `σ i` of the second one. -/
def matching (σ : t.automorphisms) : SimpleClass P.C ≃ SimpleClass Q.C :=
  (P.changeMarking σ).identification.labelMatching Q.identification

@[simp] theorem matching_apply (σ : t.automorphisms) (i : Fin n) :
    P.matching Q σ (P.labels i) = Q.labels (σ.val i) := by
  have a := (P.changeMarking σ).identification.labelMatching_apply Q.identification (σ.val i)
  change P.matching Q σ (P.labels (σ.val.symm (σ.val i))) = Q.labels (σ.val i) at a
  rwa [Equiv.symm_apply_apply] at a

theorem matching_unit (σ : t.automorphisms) :
    P.matching Q σ (fusionUnitClass k) = fusionUnitClass k :=
  (P.changeMarking σ).identification.labelMatching_unit Q.identification

theorem carries_iff_proper (σ : t.automorphisms) :
    P.Carries Q σ ↔ SimpleClass.tensorLiftIdeal k (P.matching Q σ) ≠ ⊤ :=
  (P.changeMarking_based_iff Q σ).symm.trans
    ((P.changeMarking σ).identification.basedEquivalent_iff_proper Q.identification)

/-- Forget the marking by testing all table automorphisms. -/
theorem tensor_iff_proper : IsTensorEquivalent k P.C Q.C ↔
    ∃ σ, SimpleClass.tensorLiftIdeal k (P.matching Q σ) ≠ ⊤ :=
  (P.tensor_iff_exists_carries Q).trans (exists_congr (P.carries_iff_proper Q))

end Realization

namespace BraidedRealization
variable (P : BraidedRealization.{u,v,w} k h) (Q : BraidedRealization.{u',v',w} k h)

/-- Add the crossing equations on the same candidate tensorator. -/
theorem carries_iff_proper (σ : t.automorphisms) :
    P.Carries Q σ ↔ SimpleClass.braidedLiftIdeal k
      (P.toRealization.matching Q.toRealization σ) ≠ ⊤ := by
  let e := P.toRealization.matching Q.toRealization σ
  rw [P.carries_iff_labels Q σ]
  refine Iff.trans ?_ (SimpleClass.braidedLift_iff_proper k e _
    (SimpleClass.linearModel_labels k e) (P.toRealization.matching_unit Q.toRealization σ))
  refine exists_congr fun L => ⟨fun g => ?_, fun h i => ?_⟩
  · ext a
    obtain ⟨i,rfl⟩ := P.labels.surjective a
    exact (g i).trans (P.toRealization.matching_apply Q.toRealization σ i).symm
  · rw [h]
    exact P.toRealization.matching_apply Q.toRealization σ i

theorem braided_iff_proper : Nonempty (LinearBraidedEquivalence k P.C Q.C) ↔
    ∃ σ, SimpleClass.braidedLiftIdeal k (P.toRealization.matching Q.toRealization σ) ≠ ⊤ :=
  (P.braided_iff_exists_carries Q).trans (exists_congr (P.carries_iff_proper Q))

end BraidedRealization

namespace RibbonRealization
variable (P : RibbonRealization.{u,v,w} k h) (Q : RibbonRealization.{u',v',w} k h)

theorem carries_iff_proper (σ : t.automorphisms) :
    P.Carries Q σ ↔
      SimpleClass.braidedLiftIdeal k (P.toRealization.matching Q.toRealization σ) ≠ ⊤ ∧
      ∀ i, P.twists i = Q.twists (σ.val i) :=
  and_congr (P.toBraidedRealization.carries_iff_proper Q.toBraidedRealization σ) Iff.rfl

theorem ribbon_iff_proper : P.ribbon.EquivalentOver k Q.ribbon ↔
    ∃ σ, SimpleClass.braidedLiftIdeal k (P.toRealization.matching Q.toRealization σ) ≠ ⊤ ∧
      ∀ i, P.twists i = Q.twists (σ.val i) :=
  (P.ribbon_iff_exists_carries Q).trans (exists_congr (P.carries_iff_proper Q))

attribute [local instance] BraidedFusionCategory.ofExisting

/-- For a modular realization in characteristic zero the stabilizer is
the image of the matrix symmetries with proper lifting ideals. -/
theorem modular_stabilizer_iff_proper [CharZero k] (m : P.ribbon.IsModular k)
    (σ : t.automorphisms) :
    σ ∈ MulAction.stabilizer t.automorphisms
      (Quotient.mk (modularMarkings k h).marked ⟨P,m⟩) ↔
    ∃ e : ModularDataEquiv k P.ribbon P.ribbon, P.dataLabelHom m e = σ ∧ e.liftIdeal ≠ ⊤ := by
  rw [P.modular_stabilizer_eq_image m, Subgroup.mem_map]
  refine exists_congr fun e => ?_
  rw [P.ribbon.mem_range_autoToData, e.lifts_iff_liftIdeal, and_comm]

end RibbonRealization
end CatLib.FusionTable
