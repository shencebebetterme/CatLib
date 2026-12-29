/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:26:58 +08:00
-/
module

public import CatLib.Classification.RankThree.Classification
public import CatLib.FusionCategory.NearIntegral.Table
public import CatLib.FusionCategory.Grothendieck.RealizationClasses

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

theorem near_integral : IsNearIntegralAt ℂ (e 1) :=
  (table_laws .evenE6).nearIntegralAt e h 1 (by decide) (by decide)

theorem not_weakly_integral : ¬ IsWeaklyIntegralFusion (C := C) ℂ :=
  (table_laws .evenE6).not_weaklyIntegral_of_nearIntegral e h 1
    (by decide) (by decide) (by decide)

/-- None of the even E₆ tensor categories can be braided. -/
theorem no_braiding : IsEmpty (BraidedCategory C) :=
  (table_laws .evenE6).no_braiding_of_nearIntegral e h 1
    (by decide) (by decide) (by decide) (by decide)
end

theorem no_braided_realization : IsEmpty (BraidedRealization ℂ (table_laws .evenE6)) :=
  ⟨fun P => (no_braiding _ P.toRealization.table_eq).false P.braiding⟩

theorem braided_card :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .evenE6))) = 0 := by
  exact @Nat.card_of_isEmpty _ ⟨fun q => no_braided_realization.false q.out⟩

end CatLib.EvenE6
