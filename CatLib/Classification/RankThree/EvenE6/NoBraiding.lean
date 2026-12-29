/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:26:58 +08:00
-/
module

public import CatLib.Classification.RankThree.Classification
public import CatLib.FusionCategory.NearIntegral.Fibonacci
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-! # Obstruction to a braiding on even E₆

The unit and the sign object form a fusion subcategory missing just the
noninvertible object. A braiding on a near-integral fusion category of
irrational global FP dimension forces rank two by the near-integral
Fibonacci theorem. The obstruction applies independently of any choice
of recoupling, twist, or pivotal structure.
-/

@[expose] public section
namespace CatLib.EvenE6
open CategoryTheory RankThree FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 3 ≃ SimpleClass C) (h : categoryTable ℂ e = table .evenE6)
include h

theorem near_integral : IsNearIntegralAt ℂ (e 1) := by
  have hu := ((table_laws .evenE6).simple_labels ℂ e h).1
  refine ⟨ClosedSimpleClasses.ofTensorClosed ℂ (fun i => i ≠ e 1)
    (by rw [← hu]; exact e.injective.ne (by decide)) ?_,fun _ => Iff.rfl⟩
  rintro i j l hi hj hn rfl
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  apply hn
  change categoryTable ℂ e a b 1 = 0
  rw [h]
  exact (by decide : ∀ i j, i ≠ 1 → j ≠ 1 → table .evenE6 i j 1 = 0)
    a b (fun x => hi (congrArg e x)) (fun x => hj (congrArg e x))

theorem not_weakly_integral : ¬ IsWeaklyIntegralFusion (C := C) ℂ := by
  let := Fintype.ofEquiv _ e
  have hu := ((table_laws .evenE6).simple_labels ℂ e h).1
  intro iw
  have q := (weaklyIntegral_classification_iff e hu).mp iw
  rw [h] at q
  rcases q with q|q|q <;> cases eq_of_isomorphic q

/-- None of the even E₆ tensor categories can be braided. -/
theorem no_braiding : IsEmpty (BraidedCategory C) := by
  constructor
  intro b
  let := BraidedFusionCategory.ofExisting ℂ C
  let := Fintype.ofEquiv _ e
  have t := (near_integral e h).irrational_rank (not_weakly_integral e h)
  rw [← Fintype.card_congr e,Fintype.card_fin] at t
  contradiction
end

theorem no_braided_realization : IsEmpty (BraidedRealization ℂ (table_laws .evenE6)) :=
  ⟨fun P => (no_braiding _ P.toRealization.table_eq).false P.braiding⟩

theorem braided_card :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .evenE6))) = 0 := by
  exact @Nat.card_of_isEmpty _ ⟨fun q => no_braided_realization.false q.out⟩

end CatLib.EvenE6
