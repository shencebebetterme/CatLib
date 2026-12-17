/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Dimension.FPDimIntegrality
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Positive summands of integral dimension (EGNO 3.5.6) -/

@[expose] public section
noncomputable section
namespace CatLib.PositiveBasis
variable {ι A : Type*} [Ring A] [Fintype ι] (B : PositiveBasis ι A)

private theorem norm_conjugate_le (hu : B.IsUnital) (h : B.IsTransitive) {a : A}
    (ha : ∀ i, 0 ≤ B.basis.repr a i) {z : ℂ} (hz : IsConjRoot ℚ (B.fpDim a : ℂ) z) :
    ‖z‖ ≤ B.fpDim a := by
  apply B.fpDim_conjugate_bound hu h a ha
  let emb := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have eq := minpoly.algHom_eq emb emb.injective (B.fpDim a)
  exact eq ▸ hz.aeval_eq_zero

/-- If the dimensions of two positive elements add to an integer, then the first
dimension is integral. Its conjugates cannot increase in real part, and the same
bound applied to their complements prevents them from decreasing. -/
private theorem integer_of_integer_sum (hu : B.IsUnital) (h : B.IsTransitive) {a b : A}
    (ha : ∀ i, 0 ≤ B.basis.repr a i) (hb : ∀ i, 0 ≤ B.basis.repr b i)
    (n : ℤ) (hn : B.fpDim a + B.fpDim b = (n : ℝ)) :
    ∃ m : ℤ, B.fpDim a = (m : ℝ) := by
  let x : ℂ := (B.fpDim a : ℂ)
  let y : ℂ := (B.fpDim b : ℂ)
  have ix : _root_.IsIntegral ℤ x := (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr (B.fpDim_integral hu h a)
  have total : x + y = (n : ℂ) := by dsimp [x, y]; exact_mod_cast hn
  have fixed (z : ℂ) (hz : IsConjRoot ℚ x z) : x = z := by
    have hbnd := B.norm_conjugate_le hu h ha hz
    have shift := hz.neg.add_algebraMap (n : ℚ)
    have eq : -x + algebraMap ℚ ℂ (n : ℚ) = y := by
      rw [show algebraMap ℚ ℂ (n : ℚ) = (n : ℂ) by simp, ← total]; ring
    rw [eq] at shift
    have hc := (Complex.re_le_norm _).trans (B.norm_conjugate_le hu h hb shift)
    have hr := (Complex.re_le_norm z).trans hbnd
    simp only [map_intCast, Complex.add_re, Complex.neg_re, Complex.intCast_re] at hc
    have re : z.re = B.fpDim a := by linarith
    have him : z.im = 0 := Complex.abs_re_eq_norm.mp (le_antisymm (Complex.abs_re_le_norm _) (hbnd.trans (by rw [← re]; exact le_abs_self _)))
    exact Complex.ext re.symm him.symm
  have base : x ∈ (⊥ : Subalgebra ℚ ℂ) := by
    by_contra hn
    obtain ⟨z, ne, hz⟩ := (notMem_iff_exists_ne_and_isConjRoot
      (minpoly.irreducible (ix.tower_top (A := ℚ))).separable (IsAlgClosed.splits _)).mp hn
    exact ne (fixed z hz)
  obtain ⟨q, hq⟩ : ∃ q : ℚ, algebraMap ℚ ℂ q = x := base
  have iq : _root_.IsIntegral ℤ q := by
    apply (isIntegral_ratCast_iff (K := ℂ)).mp
    change _root_.IsIntegral ℤ (algebraMap ℚ ℂ q)
    rwa [hq]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  refine ⟨m, Complex.ofReal_injective ?_⟩
  change x = _
  rw [← hq, ← hm]
  simp

/-- EGNO 3.5.6. Both positive summands of an element of integral dimension
have integral dimension. This holds for every finite transitive unital positive basis. -/
theorem integer_dimensions_of_sum (hu : B.IsUnital) (h : B.IsTransitive) {a b : A}
    (ha : ∀ i, 0 ≤ B.basis.repr a i) (hb : ∀ i, 0 ≤ B.basis.repr b i)
    (total : ∃ n : ℤ, B.fpDim (a + b) = (n : ℝ)) :
    (∃ m : ℤ, B.fpDim a = (m : ℝ)) ∧ (∃ m : ℤ, B.fpDim b = (m : ℝ)) := by
  obtain ⟨n, hn⟩ := total
  rw [map_add] at hn
  exact ⟨B.integer_of_integer_sum hu h ha hb n hn,
    B.integer_of_integer_sum hu h hb ha n ((add_comm _ _).trans hn)⟩

end CatLib.PositiveBasis
