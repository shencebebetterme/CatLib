/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.NumberTheory.TotalPositivitySum
/-
Complex roots of minimal polynomials over the rationals.
-/
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
/-! # Complex roots of minimal polynomials over `ℚ` -/

open Polynomial

namespace CatLib.MinpolyRoots

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

/-- A ring homomorphism of fields of characteristic zero preserves minimal polynomials over
`ℚ`. -/
theorem minpoly_map (f : K →+* L) (x : K) : minpoly ℚ (f x) = minpoly ℚ x :=
  minpoly.algHom_eq f.toRatAlgHom f.injective x

/-- A ring homomorphism sends an element to a root of its minimal polynomial over `ℚ`. -/
theorem aeval_map_minpoly (f : K →+* L) (x : K) : aeval (f x) (minpoly ℚ x) = 0 := by
  rw [← minpoly_map f x]
  exact minpoly.aeval ℚ (f x)

/-- In an algebraic extension of `ℚ`, every complex root of the minimal polynomial of an element
is the image of the element under a ring homomorphism to `ℂ`. -/
theorem exists_ringHom_apply_eq [Algebra.IsAlgebraic ℚ K] (x : K) {z : ℂ}
    (hz : aeval z (minpoly ℚ x) = 0) : ∃ φ : K →+* ℂ, φ x = z := by
  have h : z ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))]
    exact hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ x] at h
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ.toRingHom, hψ⟩

/-- The subfield of the elements of a field of characteristic zero that are algebraic over `ℚ`
is algebraic over `ℚ`. -/
theorem isAlgebraic_algebraicClosure (K : Type*) [Field K] [CharZero K] :
    Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K).toSubfield :=
  ⟨fun y => ((isIntegral_algHom_iff (algebraicClosure ℚ K).toSubfield.subtype.toRatAlgHom
    (algebraicClosure ℚ K).toSubfield.subtype.injective).1 y.2).isAlgebraic⟩

/-- Every complex root of the minimal polynomial over `ℚ` of an algebraic element `x` of a field
`K` is the image of `x` under a ring homomorphism to `ℂ` from the subfield of all elements of
`K` algebraic over `ℚ`. -/
theorem exists_ringHom_algebraicClosure {x : K} (hx : IsIntegral ℚ x) {z : ℂ}
    (hz : aeval z (minpoly ℚ x) = 0) :
    ∃ φ : (algebraicClosure ℚ K).toSubfield →+* ℂ, φ ⟨x, hx⟩ = z := by
  have := isAlgebraic_algebraicClosure K
  refine exists_ringHom_apply_eq (⟨x, hx⟩ : (algebraicClosure ℚ K).toSubfield) ?_
  rw [← minpoly_map (algebraicClosure ℚ K).toSubfield.subtype ⟨x, hx⟩]
  exact hz

/-- A ring homomorphism from a subfield `L` of `K` sends a member of `L` to a root of the minimal
polynomial over `ℚ` that it has as an element of `K`. -/
theorem aeval_apply_minpoly_coe {L : Subfield K} (f : L →+* ℂ) (x : L) :
    aeval (f x) (minpoly ℚ (x : K)) = 0 := by
  have h := aeval_map_minpoly f x
  rwa [← minpoly_map L.subtype x] at h

/-- If the complex roots of the minimal polynomials over `ℚ` of `x` and of `y` lie in a set
closed under addition, so do those of `x + y`. -/
theorem forall_root_add {S : Set ℂ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) {x y : K}
    (hx : ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → z ∈ S)
    (hy : ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z ∈ S) (z : ℂ)
    (hz : aeval z (minpoly ℚ (x + y)) = 0) : z ∈ S := by
  by_cases hxi : IsIntegral ℚ x
  swap
  · exact hx z (by rw [minpoly.eq_zero hxi, map_zero])
  by_cases hyi : IsIntegral ℚ y
  swap
  · exact hy z (by rw [minpoly.eq_zero hyi, map_zero])
  obtain ⟨φ, hφ⟩ := exists_ringHom_algebraicClosure (hxi.add hyi) hz
  have hz' : z = φ ⟨x, hxi⟩ + φ ⟨y, hyi⟩ := by
    rw [← hφ, ← map_add]
    rfl
  rw [hz']
  exact hS _ (hx _ (aeval_apply_minpoly_coe φ ⟨x, hxi⟩)) _
    (hy _ (aeval_apply_minpoly_coe φ ⟨y, hyi⟩))

/-- The complex roots of the minimal polynomial over `ℚ` of an element are among those of every
nonzero rational polynomial vanishing at it. -/
theorem aeval_eq_zero_of_aeval_minpoly {x : K} {p : ℚ[X]} (hp : aeval x p = 0) {z : ℂ}
    (hz : aeval z (minpoly ℚ x) = 0) : aeval z p = 0 := by
  obtain ⟨q, rfl⟩ := minpoly.dvd ℚ x hp
  rw [map_mul, hz, zero_mul]

end CatLib.MinpolyRoots

namespace CatLib
variable {K : Type*} [Field K] [CharZero K] {x : K}

/-- An embedding test for total positivity can equally be made on the roots
of the rational minimal polynomial. The root condition excludes transcendental
elements, since zero is a root of the zero polynomial. -/
theorem isTotallyPositiveAlgebraic_iff_minpoly :
    IsTotallyPositiveAlgebraic x ↔
      ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → ∃ t : ℝ, 0 < t ∧ z = (t : ℂ) := by
  constructor
  · rintro ⟨hx, pos⟩ z hz
    obtain ⟨φ, rfl⟩ := MinpolyRoots.exists_ringHom_algebraicClosure (x := x) hx hz
    exact pos φ.toRatAlgHom
  · intro pos
    have hx : IsIntegral ℚ x := by
      by_contra hn
      obtain ⟨t, ht, he⟩ := pos 0 (by rw [minpoly.eq_zero hn, map_zero])
      exact ht.ne' (Complex.ofReal_eq_zero.mp he.symm)
    refine ⟨hx, fun φ => pos _ ?_⟩
    exact MinpolyRoots.aeval_apply_minpoly_coe
      (L := (algebraicClosure ℚ K).toSubfield) φ.toRingHom ⟨x, hx⟩

/-- A nonzero root of a monic integer polynomial with only nonnegative
real roots is a totally positive algebraic integer. -/
theorem IsTotallyPositiveAlgebraic.of_nonneg_roots (hx : x ≠ 0)
    {P : ℤ[X]} (hP : P.Monic) (hroot : aeval x P = 0)
    (hnonneg : ∀ z : ℂ, aeval z P = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ)) :
    IsTotallyPositiveAlgebraic x := by
  have hi : IsIntegral ℤ x := ⟨P, hP, hroot⟩
  have hm : x ∈ algebraicClosure ℚ K := hi.tower_top
  let y : algebraicClosure ℚ K := ⟨x, hm⟩
  refine ⟨hm, fun σ => ?_⟩
  have hy : aeval y P = 0 :=
    Subtype.ext ((aeval_algHom_apply ((algebraicClosure ℚ K).val.restrictScalars ℤ)
      y P).symm.trans hroot)
  obtain ⟨r, hr, e⟩ := hnonneg (σ y)
    ((aeval_algHom_apply (σ.restrictScalars ℤ) y P).trans (by rw [hy, map_zero]))
  have hne : σ y ≠ 0 := (map_ne_zero σ).mpr (fun h => hx (congrArg Subtype.val h))
  exact ⟨r, lt_of_le_of_ne hr (fun h => hne (e.trans (by rw [← h, Complex.ofReal_zero]))), e⟩

end CatLib
