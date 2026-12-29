/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:12:12 +08:00
-/
import CatLib.Models.SlTwo.OddStandard

/-! # Odd-level SU(2) generators in the ordinary and super-Witt groups -/

noncomputable section
open CategoryTheory CatLib CatLib.Witt CatLib.SlTwo
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "S" => (Subtype.val (WZW.Generation.primeLine (Subtype.mk 2 Nat.prime_two)))

example : classOf (SU2.wittModel 1) = S ∧
    classOf (SU2.wittModel 3) = classOf (SU2.evenWittModel (k:=3) (by decide)) - S ∧
    classOf (SU2.wittModel 5) = classOf (SU2.evenWittModel (k:=5) (by decide)) + S := by
  refine ⟨SU2.witt_one,?_,?_⟩
  · rw [SU2.odd_witt (by decide),LowRankPointed.Two.value_eq,sub_eq_add_neg]
    rfl
  rw [SU2.odd_witt (by decide),LowRankPointed.Two.value_eq]
  rfl

example {X Y : Model ℂ} (e : Fin 8 ≃ SimpleClass X.C) (h : categoryTable ℂ e = table 7)
    (f : Fin 8 ≃ SimpleClass Y.C) (g : categoryTable ℂ f = table 7) :
    IsCompletelyAnisotropic ℂ X.C ∧ addOrderOf (classOf X) = 0 ∧
      (classOf X = classOf Y ↔ Nonempty (LinearBraidedEquivalence ℂ X.C Y.C)) := by
  have a : OddWitt.Realizes 7 X := FusionTable.relabels_iff_exists_categoryTable.mpr ⟨e,h⟩
  have b : OddWitt.Realizes 7 Y := FusionTable.relabels_iff_exists_categoryTable.mpr ⟨f,g⟩
  exact ⟨OddWitt.anisotropic (by decide) (by decide) a,OddWitt.order (by decide) (by decide) a,
    OddWitt.witt_eq_iff (by decide) (by decide) a b⟩

example : Nat.card (Quotient (modelEquivalence (OddWitt.Realizes 7))) = 12 ∧
    Nat.card {x // ∃ X, OddWitt.Realizes 7 X ∧ SuperWitt.baseChange ℂ (classOf X) = x} = 6 := by
  rw [OddWitt.card_braided (by decide) (by decide), OddWitt.card_super (by decide) (by decide)]
  decide +kernel

example : ((Fin 3 → ℤ) × ZMod 4) ≃+ OddWitt.subgroup 7 :=
  OddWitt.coordinates (k:=7) (by decide) (by decide)

example : (Fin 3 → ℤ) ≃+ (OddWitt.subgroup 7).map (SuperWitt.baseChange ℂ) :=
  OddWitt.superCoordinates (k:=7) (by decide) (by decide)

example (k : ℕ) (o : k % 2 = 1) (a : 3 ≤ k) (x : WittGroup ℂ) (h : x ∈ OddWitt.subgroup k) :
    IsOfFinAddOrder x ↔ x ∈ AddSubgroup.zmultiples (4 • classOf Ising.model) :=
  OddWitt.torsion_iff o a h

example (f : ℕ ↪ ℕ) :
    ((⨁ _ : OddWitt.Roots f, ℤ) × ZMod 4) ≃+ OddWitt.levels f :=
  OddWitt.levelsCoordinates f

example (s : Finset ℕ) (c : ℕ → ℤ) :
    (∑ i ∈ s, c i • classOf (SU2.wittModel (2*i+3))) ∈ pointedSubgroup ℂ ⊔ isingSubgroup ℂ ↔
      ∀ i ∈ s, c i = 0 :=
  SU2.Odd.linear_relation s c

example : ((⨁ _ : ℕ, ℤ) × ZMod 8) ≃+ SU2.Odd.standard := SU2.Odd.coordinates
example : ((⨁ _ : ℕ, ℤ) × ZMod 2) ≃+ SU2.Odd.standard.map (SuperWitt.baseChange ℂ) :=
  SU2.Odd.superCoordinates

#print axioms CatLib.SlTwo.SU2.odd_witt
#print axioms CatLib.SlTwo.OddWitt.classified
#print axioms CatLib.SlTwo.OddWitt.allCoordinates
#print axioms CatLib.SlTwo.SU2.Odd.linear_relation
