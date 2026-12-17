/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:30:17 +08:00
-/
import CatLib.TwoCategory.Structural.Rigidity.Specialization
import CatLib.TwoCategory.Structural.Rigidity.Wreath

/-! # Standalone clients of scalar higher rigidity

The same binary cup product extends over a direct product and fails
to extend over a split index-two extension of the direct product.
-/

noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
universe u v

section Fields
variable {G H k : Type u} [Group G] [Group H] [Field k]

example [Finite G] [CharZero k] (M : Model G (PowerSeries k)ˣ) :
    Nonempty (MonoidalBiequivalence M (undeformed M)) :=
  ⟨(formal_rigidity M).choose⟩

example [Finite G] [Finite H] [IsAlgClosed k] (M : Model G kˣ) (i : G →* H) :
    Finite (Quotient (Marked.setoid i M)) := Marked.finite_marked i M

example [Fintype G] [Fintype H] [CharZero k] [IsAlgClosed k] (i : G →* H)
    (M : Model G (PowerSeries k)ˣ) : Finite (Quotient (Marked.setoid i M)) := by
  let := Marked.finite_marked i (mapModel (residue k) M)
  exact Finite.of_equiv _ (Marked.formal i M).symm

example [IsAlgClosed k] (b : ℕ) : Finite (Classes.{v} k b) := finite_bounded_rank k b

example [IsAlgClosed k] (X : Presentation.{v} k) : X.rank = Nat.card X.grades := X.rank_eq

end Fields

section Examples
variable (k : Type) [Field k] [CharZero k]

private def signTwist : Model Klein kˣ := Model.twist (Binary.cocycle k) (Binary.normalized k)

example : Nonempty (Extension (MonoidHom.inl Klein Klein) (signTwist k)) := by
  apply (extension_iff (i := MonoidHom.inl Klein Klein)
    (fun _ _ e => congrArg Prod.fst e) _).mpr
  exact obstruction_retract _ (MonoidHom.fst Klein Klein) rfl _

example : obstruction (Wreath.base Klein)
    (restrict (MonoidHom.fst Klein Klein) (signTwist k)) ≠ 0 :=
  Wreath.obstructed _ (Binary.twist_nontrivial k)

example : ¬ Nonempty (Marked (Wreath.base Klein)
    (restrict (MonoidHom.fst Klein Klein) (signTwist k))) := by
  rw [Marked.exists_iff]
  exact Wreath.obstructed _ (Binary.twist_nontrivial k)

example : Nat.card (Wreath.Ambient Klein) = 32 := Wreath.order_example

end Examples

#print axioms IsFourCocycle.pow_card
#print axioms exists_root_representative
#print axioms finite_four_cohomology
#print axioms Presentation.rank_eq
#print axioms Presentation.rank_invariant
#print axioms exists_code
#print axioms classify_surjective
#print axioms finite_bounded_rank
#print axioms lift_model
#print axioms gauge_same_reduction
#print axioms lift_gauge
#print axioms lift_change
#print axioms reductionEquiv
#print axioms fourthEquiv
#print axioms finite_maps
#print axioms henselianFourth
#print axioms formal_rigidity
#print axioms formal_map_rigidity
#print axioms seriesFourth
#print axioms restriction_apply
#print axioms obstruction_zero_iff
#print axioms obstruction_retract
#print axioms strictify
#print axioms extension_iff
#print axioms extensionClasses
#print axioms extensionKernel
#print axioms finite_extensions
#print axioms Marked.finite_marked
#print axioms Marked.card_marked_le
#print axioms Marked.obstruction_specializes
#print axioms Marked.specialize
#print axioms Marked.formal
#print axioms Sequence.component
#print axioms Sequence.embed_local
#print axioms Sequence.factor
#print axioms Sequence.rank
#print axioms conjugateGauge
#print axioms obstructed_by_conjugacy
#print axioms Wreath.sequence
#print axioms Wreath.order_example
#print axioms Wreath.klein_no_extension

end CatLib.TwoCategory.Structural.Rigidity
