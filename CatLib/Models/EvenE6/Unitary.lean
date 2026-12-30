/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Unitary
public import CatLib.FusionCategory.FusionMultiplicity.Specialization
public import CatLib.Models.EvenE6.Category
public import CatLib.Models.EvenE6.Orthogonality

/-! # The even E₆ unitary tensor model

Dividing the vertex basis vectors by the square roots of their positive
squared norms gives orthonormal tensor bases. In these bases the explicit
reverse associator is the adjoint of the forward associator.
-/

@[expose] public section
noncomputable section
open CategoryTheory CatLib
open CatLib.FusionMultiplicity
namespace CatLib.EvenE6

/-- The factor converting the published vertex generator into a unit vector. -/
def vertexScale (a b c : Label) : ℂˣ :=
  (Units.mk0 ((Real.sqrt (vertexWeight a b c) : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (vertexWeight_pos a b c)).ne'))⁻¹

@[simp] private theorem vertexScale_star (a b c : Label) :
    star (vertexScale a b c : ℂ) = vertexScale a b c := by simp [vertexScale]

private theorem vertexScale_sq (a b c : Label) :
    (vertexScale a b c : ℂ)^2 = (vertexWeight a b c : ℂ)⁻¹ := by
  simp only [vertexScale, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]
  congr 1
  exact_mod_cast Real.sq_sqrt (vertexWeight_pos a b c).le

private theorem weighted (a b c d : Label) (p q : ChannelPath) :
    recoupling.G a b c d p q * ((vertexWeight a b p.1 : ℂ) * vertexWeight p.1 c d) =
      star (recoupling.F a b c d p q) * ((vertexWeight b c q.1 : ℂ) * vertexWeight a q.1 d) := by
  change supported G a b c d p q * _ = star (supported F a b c d p q) * _
  by_cases h : rules.leftValid a b c d p ∧ rules.rightValid a b c d q
  · obtain ⟨hi,hj⟩ : p.2.1.val < multiplicity a b p.1 ∧ p.2.2.val < multiplicity p.1 c d := by
      simpa [Rules.leftValid, rules] using h.1
    obtain ⟨hk,hl⟩ : q.2.1.val < multiplicity b c q.1 ∧ q.2.2.val < multiplicity a q.1 d := by
      simpa [Rules.rightValid, rules] using h.2
    simpa only [supported,ite_eq_left h] using
      recoupling_weighted_adjoint a b c d p.1 ⟨_,hi⟩ ⟨_,hj⟩ q.1 ⟨_,hk⟩ ⟨_,hl⟩
  · simp [supported,h]

/-- The normalized forward associator entry is the adjoint of the normalized reverse entry. -/
theorem normalized_adjoint (a b c d : Label) (p q : ChannelPath) :
    let R := Hilbert.pathRatio vertexScale a b c d p.1 a b c q.1
    star (R * recoupling.F a b c d p q) = R⁻¹ * recoupling.G a b c d p q := by
  let R := Hilbert.pathRatio vertexScale a b c d p.1 a b c q.1
  let L : ℂ := (vertexWeight a b p.1 : ℂ) * vertexWeight p.1 c d
  let T : ℂ := (vertexWeight b c q.1 : ℂ) * vertexWeight a q.1 d
  have ne : R ≠ 0 := by simp [R, Hilbert.pathRatio]
  have NL : L ≠ 0 := by
    dsimp [L]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (vertexWeight_pos ..).ne') (Complex.ofReal_ne_zero.mpr (vertexWeight_pos ..).ne')
  have sq : R^2 = T / L := by
    simp [R, mul_pow, vertexScale_sq, L, T, div_eq_mul_inv, mul_comm, mul_left_comm]
  have self : star R = R := by simp [R, Hilbert.pathRatio]
  change star (R * _) = R⁻¹ * _
  rw [star_mul', self, ← div_eq_inv_mul]
  apply (eq_div_iff ne).mpr
  rw [mul_right_comm, ← pow_two, sq, div_mul_eq_mul_div]
  apply (div_eq_iff NL).mpr
  simpa [L, T, mul_comm] using (weighted a b c d p q).symm

/-- A recoupling of the even E₆ rules with the indicated metric yields a Hilbert model. -/
def ofAdjoint (A : rules.Recoupling ℂ)
    (adj : ∀ (a b c d : Label) (p q : ChannelPath),
      let R := Hilbert.pathRatio vertexScale a b c d p.1 a b c q.1
      star (R * A.F a b c d p q) = R⁻¹ * A.G a b c d p q) :
    GradedHilbert.UnitaryModel A.Space :=
  Hilbert.ofWeightedRecoupling vertexScale A
    (fun a => by apply Units.ext; simp [vertexScale, vertexWeight, rules])
    (fun a => by apply Units.ext; simp [vertexScale, vertexWeight, rules])
    adj

/-- The actual even E₆ category admits a finite C*-tensor realization. -/
def unitaryModel : GradedHilbert.UnitaryModel Category :=
  ofAdjoint recoupling normalized_adjoint

/-- Complex conjugation gives a second Hilbert model with the same
positive vertex lengths and the opposite imaginary phase. -/
def conjugateUnitaryModel :
    GradedHilbert.UnitaryModel (recoupling.map starRingAut.toRingHom).Space :=
  ofAdjoint _ fun a b c d p q => by
    change star (_ * star (recoupling.F a b c d p q)) =
      _ * star (recoupling.G a b c d p q)
    have h := congrArg star (normalized_adjoint a b c d p q)
    simpa only [star_mul',star_inv₀,Hilbert.pathRatio,star_div₀,vertexScale_star] using h

end CatLib.EvenE6
