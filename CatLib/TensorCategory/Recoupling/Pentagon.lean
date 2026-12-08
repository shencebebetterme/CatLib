/-
Adapted from PaperLib.CategoryTheory.Monoidal.TambaraYamagami (e40841e3).
Released under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! # The multiplicity-free pentagon and changes of trivalent bases -/

@[expose] public section

namespace CatLib.Recoupling

/-- An associator coefficient with three input labels, an output and two intermediate labels. -/
abbrev FSymbol (I k : Type*) := I → I → I → I → I → I → k

/-- Moore–Seiberg pentagon on admissible paths for a multiplicity-free fusion rule `fus` and
`6`-index `F`-symbol `F` over a finite simple-object index set `I`. -/
def SatisfiesPentagon {I k : Type*} [Fintype I] [CommSemiring k]
    (fus : I → I → I → ℕ) (F : FSymbol I k) : Prop :=
  ∀ x₁ x₂ x₃ x₄ x₅ p q r t : I,
    fus x₁ x₂ p ≠ 0 → fus p x₃ q ≠ 0 → fus q x₄ x₅ ≠ 0 →
    fus x₃ x₄ r ≠ 0 → fus x₂ r t ≠ 0 → fus x₁ t x₅ ≠ 0 →
    F p x₃ x₄ x₅ q r * F x₁ x₂ r x₅ p t =
      ∑ u : I, F x₁ x₂ x₃ q p u * F x₁ u x₄ x₅ q t * F x₂ x₃ x₄ t u r

/-- Trivalent vertex basis gauge transformation of a `6`-index `F`-symbol `F` by a unit-valued
rescaling `u : I → I → I → kˣ`. -/
def gaugeTransform {I k : Type*} [CommSemiring k] (u : I → I → I → kˣ)
    (F : FSymbol I k) (x₁ x₂ x₃ x₄ p q : I) : k :=
  (((u x₁ x₂ p * u p x₃ x₄ * (u x₂ x₃ q * u x₁ q x₄)⁻¹ : kˣ) : k)) * F x₁ x₂ x₃ x₄ p q

@[simp, grind =] theorem gaugeTransform_apply {I k : Type*} [CommSemiring k]
    (u : I → I → I → kˣ) (F : FSymbol I k) (x₁ x₂ x₃ x₄ p q : I) :
    gaugeTransform u F x₁ x₂ x₃ x₄ p q =
      (((u x₁ x₂ p * u p x₃ x₄ * (u x₂ x₃ q * u x₁ q x₄)⁻¹ : kˣ) : k)) * F x₁ x₂ x₃ x₄ p q := rfl

/-- The identity gauge leaves every coefficient unchanged. -/
@[simp] theorem gaugeTransform_one {I k : Type*} [CommSemiring k] (F : FSymbol I k) :
    gaugeTransform 1 F = F := by
  funext a b c d p q
  simp [gaugeTransform]

/-- Independent vertex rescalings compose by pointwise multiplication. -/
theorem gaugeTransform_mul {I k : Type*} [CommSemiring k] (u v : I → I → I → kˣ) (F : FSymbol I k) :
    gaugeTransform (u * v) F = gaugeTransform u (gaugeTransform v F) := by
  funext a b c d p q
  simp only [gaugeTransform, Pi.mul_apply, mul_inv_rev, Units.val_mul]
  ring

private lemma satisfiesPentagon_gaugeTransform_imp {I k : Type*} [Fintype I] [CommSemiring k]
    {fus : I → I → I → ℕ} (u : I → I → I → kˣ) {F : FSymbol I k}
    (hF : SatisfiesPentagon fus F) : SatisfiesPentagon fus (gaugeTransform u F) := by
  let g : FSymbol I kˣ := fun x₁ x₂ x₃ x₄ p q ↦
    u x₁ x₂ p * u p x₃ x₄ * (u x₂ x₃ q * u x₁ q x₄)⁻¹
  have hg : ∀ x₁ x₂ x₃ x₄ p q, gaugeTransform u F x₁ x₂ x₃ x₄ p q =
      ((g x₁ x₂ x₃ x₄ p q : kˣ) : k) * F x₁ x₂ x₃ x₄ p q := fun _ _ _ _ _ _ ↦ rfl
  intro x₁ x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht htx₅
  simp_rw [hg]
  have hp_eq := congrArg (fun z : k ↦ ((g p x₃ x₄ x₅ q r * g x₁ x₂ r x₅ p t : kˣ) : k) * z)
    (hF x₁ x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht htx₅)
  have hLHS : ((g p x₃ x₄ x₅ q r : kˣ) : k) * F p x₃ x₄ x₅ q r *
      (((g x₁ x₂ r x₅ p t : kˣ) : k) * F x₁ x₂ r x₅ p t) =
      ((g p x₃ x₄ x₅ q r * g x₁ x₂ r x₅ p t : kˣ) : k) *
        (F p x₃ x₄ x₅ q r * F x₁ x₂ r x₅ p t) := by simp only [Units.val_mul]; ring
  rw [hLHS, hp_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hkey : g p x₃ x₄ x₅ q r * g x₁ x₂ r x₅ p t =
      g x₁ x₂ x₃ q p v * g x₁ v x₄ x₅ q t * g x₂ x₃ x₄ t v r :=
    Additive.ofMul.injective (by simp only [g, ofMul_mul, ofMul_inv]; abel)
  rw [hkey]
  simp only [Units.val_mul]
  ring

/-- Any trivalent vertex gauge transformation `u : I → I → I → kˣ` preserves `SatisfiesPentagon`. -/
theorem gaugeTransform_iff {I k : Type*} [Fintype I] [CommSemiring k]
    (fus : I → I → I → ℕ) (u : I → I → I → kˣ) (F : FSymbol I k) :
    SatisfiesPentagon fus (gaugeTransform u F) ↔ SatisfiesPentagon fus F := by
  refine ⟨fun h ↦ ?_, satisfiesPentagon_gaugeTransform_imp u⟩
  simpa only [← gaugeTransform_mul, inv_mul_cancel, gaugeTransform_one] using
    (satisfiesPentagon_gaugeTransform_imp u⁻¹ h)


end CatLib.Recoupling
