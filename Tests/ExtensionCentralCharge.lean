/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:30:29 +08:00
-/
import CatLib.FusionCategory.ModularExtension.Minimal.AdditiveInvariant
import CatLib.FusionCategory.ModularExtension.Sixteen.Charge

/-! # Additive central charge, fusion rules and the two real phases -/

open CategoryTheory CatLib CatLib.TensorCategory CatLib.FusionCenter

noncomputable section

section Minimal
open MinimalExtension

example : Additive (MinimalMext (SVec ℂ)) ≃+
    AddSubgroup.zmultiples ((1 / 2 : ℚ) : AddCircle (8 : ℚ)) := additiveInvariantEquiv

example (A B R : MinimalExtension (SVec ℂ))
    (h : IsRelativeProductOverSVec A.ι B.ι R.ι) :
    R.additiveInvariant = A.additiveInvariant + B.additiveInvariant :=
  additiveInvariant_of_product h

example (E : MinimalExtension (SVec ℂ)) (n : ℤ) (hn : Odd n)
    (h : E.additiveInvariant = ((n / 2 : ℚ) : AddCircle (8 : ℚ))) :
    Sixteen.IsIsingType (E.invariantRoot.val : ℂ) E.ι := by
  rw [← chargePhase_additiveInvariant,h]
  exact (type_of_half_index E n h).1 hn

example (E : MinimalExtension (SVec ℂ)) (h : E.additiveInvariant = 0) :
    Sixteen.IsKleinType 1 E.ι := by
  have he := type_of_half_index E 0 (by simpa using h)
  simpa using he.2.1 (dvd_zero _)

example (m n : ℤ) (e : chargePhase ((m / 2 : ℚ) : AddCircle (8 : ℚ)) =
    chargePhase ((n / 2 : ℚ) : AddCircle (8 : ℚ))) : (16 : ℤ) ∣ m - n :=
  (half_index_eq_iff m n).mp (chargePhase_injective e)

example (A : ModularExtension (SVec ℂ)) :
    A.toMinimal.additiveInvariant = (Mext.charge (Additive.ofMul A.cls)).val :=
  congrArg Subtype.val (additiveInvariantEquiv_forget A.cls)

#print axioms additiveCentralCharge_eq_iff
#print axioms additiveInvariantEquiv_forget
#print axioms Sixteen.odd_trace
#print axioms HalfCharges.rootEquiv
#print axioms additiveInvariantEquiv
#print axioms additiveInvariant_of_product
#print axioms type_of_half_index

end Minimal

example : Additive (Mext (SVec ℂ)) ≃+
    AddSubgroup.zmultiples ((1 / 2 : ℚ) : AddCircle (8 : ℚ)) :=
  Mext.charge

example (A G R : ModularExtension (SVec ℂ)) (h : IsProductOverSVec A G R) :
    Mext.charge (Additive.ofMul A.cls) + Mext.charge (Additive.ofMul G.cls) =
      Mext.charge (Additive.ofMul R.cls) := by
  rw [← map_add, ← (Mext.mul_eq_iff A G R).mpr h]
  rfl

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {ι : SVec ℂ ⥤ C}
  [ι.Braided] (h : IsMinimalExtension ι) {r : RibbonStructure C} (hr : PositiveRibbon r)

example : (∃ A : ModularExtension (SVec ℂ), LinearBraidedEquivalence.Over ℂ A.ι ι) ∧
    ∃ s : RibbonStructure C, PositiveRibbon s ∧ s.IsModular ℂ :=
  ⟨h.exists_modularExtension_sVec, Mext.exists_positiveRibbon h⟩

variable [Fintype (SimpleClass C)]

example (A : ModularExtension (SVec ℂ)) (f : LinearBraidedEquivalence.Over ℂ A.ι ι) :
    (Mext.charge (Additive.ofMul A.cls)).val = additiveCentralCharge r ∧
      ∀ q : ℚ, additiveCentralCharge r = q ↔
        multiplicativeCentralCharge r = Complex.exp (2 * Real.pi * Complex.I * q / 8) := by
  rw [← Mext.charge_eq A f hr]
  exact ⟨rfl, Mext.exp_charge A f hr⟩

example : Sixteen.IsInvariant ι (multiplicativeCentralCharge r) ∧
    ∃ n : ℤ, ∀ m : ℤ, multiplicativeCentralCharge r =
      Complex.exp (2 * Real.pi * Complex.I * (m / 2) / 8) ↔ (16 : ℤ) ∣ m - n := by
  obtain ⟨n, e⟩ := h.exists_charge_index hr
  refine ⟨h.isInvariant_charge hr, n, fun m => ?_⟩
  rw [e, HalfCharges.phase_int, HalfCharges.phase_int, eq_comm, HalfCharges.phase_eq_iff]

variable {n : ℤ}
  (e : multiplicativeCentralCharge r = Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8))

include h hr e

example (odd : Odd n) :
    Sixteen.IsIsingType (multiplicativeCentralCharge r) ι ∧ Nat.card (SimpleClass C) = 3 :=
  ⟨(h.ising_of_odd hr e odd).1, (h.ising_of_odd hr e odd).2.1⟩

example (even : Even n) :
    IsPointedTensorCategory (C := C) ∧ Nat.card (SimpleClass C) = 4 ∧
    ((4 : ℤ) ∣ n → Sixteen.IsKleinType (multiplicativeCentralCharge r) ι) ∧
    (¬ (4 : ℤ) ∣ n → Sixteen.IsCyclicType (multiplicativeCentralCharge r) ι) := by
  obtain ⟨p, d, k, c, _⟩ := h.pointed_of_even hr e even
  exact ⟨p, d, fun t => (k t).1, fun t => (c t).1⟩

example (hn : (16 : ℤ) ∣ n) : Nonempty (LinearBraidedEquivalence ℂ C
    (VecG ℂ (AbelianThreeCocycle.associator (VecG.kleinSign 0)))) :=
  h.toricCode hr e hn

example (hn : (16 : ℤ) ∣ n - 8) : Nonempty (LinearBraidedEquivalence ℂ C
    (VecG ℂ (AbelianThreeCocycle.associator (VecG.kleinSign 1)))) :=
  h.threeFermion hr e hn
