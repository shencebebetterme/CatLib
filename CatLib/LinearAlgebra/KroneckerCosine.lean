/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Kronecker's cosine bound for totally positive spectra below four -/

@[expose] public section
noncomputable section
open Polynomial IntermediateField
open scoped IntermediateField
namespace CatLib
private def circlePoint (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)
private def circleValue (z : ℂ) := z + z⁻¹ + 2

private theorem circleValue_point (x : ℝ) :
    circleValue (circlePoint x) = ((2 * Real.cos x + 2 : ℝ) : ℂ) := by
  unfold circleValue circlePoint
  rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  simp only [Complex.cos_neg, Complex.sin_neg]
  ring

private theorem exists_circlePoint {t : ℝ} (ht : 0 ≤ t) (h4 : t ≤ 4) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ = 1 ∧ circleValue z = (t : ℂ) := by
  let x := Real.arccos ((t-2)/2)
  refine ⟨circlePoint x, Complex.exp_ne_zero _, ?_, ?_⟩
  · simp [circlePoint, Complex.norm_exp]
  · rw [circleValue_point, Complex.ofReal_inj, show Real.cos x = (t-2)/2 from Real.cos_arccos (by linarith) (by linarith)]
    ring

private theorem norm_one_of_circleValue {z : ℂ} (hn : z ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (h4 : t ≤ 4) (eq : circleValue z = (t : ℂ)) : ‖z‖ = 1 := by
  obtain ⟨w, hw, norm, ew⟩ := exists_circlePoint ht h4
  have same := eq.trans ew.symm
  unfold circleValue at same
  have ze : (z-w)*(z-w⁻¹) = 0 := by
    field_simp [hn, hw] at same ⊢
    linear_combination same
  rcases mul_eq_zero.mp ze with l | r
  · rwa [sub_eq_zero.mp l]
  · rw [sub_eq_zero.mp r, norm_inv, norm, inv_one]

private theorem integral_of_circleValue {z : ℂ} (hz : z ≠ 0) (hi : IsIntegral ℤ (circleValue z)) :
    IsIntegral ℤ z := by
  let R := integralClosure ℤ ℂ
  let a : R := ⟨2 - circleValue z, (isIntegral_natCast (R := ℤ) (B := ℂ) 2).sub hi⟩
  apply isIntegral_trans (A := R) z
  refine ⟨X^2 + (C a * X + 1), monic_X_pow_add (by compute_degree!), ?_⟩
  change aeval z (X ^ 2 + (C a * X + 1)) = 0
  simp only [map_add, map_pow, map_mul, aeval_X, aeval_C, map_one]
  change z^2 + ((2 - (z + z⁻¹ + 2))*z + 1) = 0
  field_simp
  ring

private theorem circlePoint_pow (x : ℝ) (k : ℕ) :
    circlePoint x ^ k = circlePoint (k*x) := by
  unfold circlePoint
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem cos_multiple_le {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hkn : k < n) :
    Real.cos ((k : ℝ) * (2 * Real.pi / n)) ≤ Real.cos (2 * Real.pi / n) := by
  let a := 2 * Real.pi / n
  have nn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ap : 0 ≤ a := by dsimp [a]; positivity
  have na : (n : ℝ) * a = 2 * Real.pi := by dsimp [a]; field_simp
  have low : a ≤ k * a := le_mul_of_one_le_left ap (by exact_mod_cast hk)
  by_cases h : (k : ℝ) * a ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ap h low
  · change Real.cos ((k : ℝ) * a) ≤ Real.cos a
    rw [← Real.cos_two_pi_sub ((k : ℝ) * a)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi ap (by linarith)
    have kn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    have le := mul_le_mul_of_nonneg_right kn ap
    linarith [na]

/-- The largest root of a monic integer polynomial with every complex root in
the real interval `[0,s]`, where `s < 4`, is the square of `2 cos(π/n)`. -/
theorem kronecker_max_root (p : ℤ[X]) (hm : p.Monic) {s : ℝ} (hs : 0 ≤ s) (h4 : s < 4)
    (root : aeval (s : ℂ) p = 0)
    (bound : ∀ z : ℂ, aeval z p = 0 → ∃ t : ℝ, 0 ≤ t ∧ t ≤ s ∧ z = (t : ℂ)) :
    ∃ n : ℕ, 2 ≤ n ∧ s = (2 * Real.cos (Real.pi / n)) ^ 2 := by
  classical
  obtain ⟨q, qn, _, eq⟩ := exists_circlePoint hs h4.le
  have hi : IsIntegral ℤ q := integral_of_circleValue qn (eq ▸ ⟨p, hm, root⟩)
  let K := ℚ⟮q⟯
  let Q : K := AdjoinSimple.gen ℚ q
  have hq : (Q : ℂ) = q := rfl
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional (hi.tower_top (A := ℚ))
  let : NumberField K := { to_finiteDimensional := inferInstance }
  have iQ : IsIntegral ℤ Q := (isIntegral_algebraMap_iff (A := K) (B := ℂ)).mp hi
  have nQ : Q ≠ 0 := fun e => qn (by rw [← hq, e]; rfl)
  let y : K := Q + Q⁻¹ + 2
  have py : aeval y p = 0 := by
    apply (algebraMap K ℂ).injective
    have h := aeval_algHom_apply (IsScalarTower.toAlgHom ℤ K ℂ) y p
    change aeval (circleValue q) p = algebraMap K ℂ (aeval y p) at h
    rw [← h, eq, root, map_zero]
  have all (φ : K →+* ℂ) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ s ∧ circleValue (φ Q) = (t : ℂ) := by
    apply bound
    have e := aeval_algHom_apply φ.toIntAlgHom y p
    have v : φ y = circleValue (φ Q) := by simp [y, circleValue, ← one_add_one_eq_two]
    change aeval (φ y) p = φ (aeval y p) at e
    rw [← v, e, py, map_zero]
  obtain ⟨m, pm, tors⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ nQ iQ (fun φ => by
    obtain ⟨t, ht, ts, ev⟩ := all φ
    exact (norm_one_of_circleValue ((_root_.map_ne_zero φ).mpr nQ) ht (ts.trans h4.le) ev).le)
  have torsq : q ^ m = 1 := by
    have mapped := congrArg (algebraMap K ℂ) tors
    rw [map_pow, map_one] at mapped
    exact mapped
  let n := orderOf q
  have np : 0 < n := orderOf_pos_iff.mpr ((isOfFinOrder_iff_pow_eq_one).mpr ⟨m, pm, torsq⟩)
  have q1 : q ≠ 1 := by
    intro e
    have es : (4 : ℂ) = (s : ℂ) := by norm_num [e, circleValue] at eq; exact eq
    exact h4.ne (by exact_mod_cast es.symm)
  have nn : 2 ≤ n := by
    have ne : n ≠ 1 := fun e => q1 (orderOf_eq_one_iff.mp e)
    omega
  let : NeZero n := ⟨np.ne'⟩
  let angle := 2 * Real.pi / n
  let ζ := circlePoint angle
  have prim : IsPrimitiveRoot ζ n := by
    convert Complex.isPrimitiveRoot_exp n np.ne' using 1
    unfold ζ circlePoint angle
    push_cast
    ring_nf
  have qp : IsPrimitiveRoot q n := IsPrimitiveRoot.orderOf q
  have mp : minpoly ℚ q = minpoly ℚ ζ := (cyclotomic_eq_minpoly_rat qp np).symm.trans (cyclotomic_eq_minpoly_rat prim np)
  have zr : ζ ∈ (minpoly ℚ q).aroots ℂ := mem_aroots.mpr ⟨minpoly.ne_zero (hi.tower_top (A := ℚ)), mp ▸ minpoly.aeval ℚ ζ⟩
  let φ := (algHomAdjoinIntegralEquiv ℚ (hi.tower_top (A := ℚ))).symm ⟨ζ, zr⟩
  have φq : φ Q = ζ := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ _ _
  obtain ⟨t, _, ts, val⟩ := all φ.toRingHom
  change circleValue (φ Q) = _ at val
  rw [φq, circleValue_point, Complex.ofReal_inj] at val
  obtain ⟨k, kn, ek⟩ := prim.eq_pow_of_pow_eq_one qp.pow_eq_one
  have kp : 0 < k := Nat.pos_of_ne_zero fun e => q1 (by simpa [e] using ek.symm)
  have qs : 2 * Real.cos (k * angle) + 2 = s := by
    rw [← ek] at eq
    rw [show ζ ^ k = _ from circlePoint_pow angle k, circleValue_point, Complex.ofReal_inj] at eq
    exact eq
  have le := cos_multiple_le nn kp kn
  change Real.cos (k * angle) ≤ Real.cos angle at le
  have top : s = 2 * Real.cos angle + 2 := by linarith
  refine ⟨n, nn, ?_⟩
  rw [top, show angle = 2 * (Real.pi/n) by dsimp [angle]; ring, Real.cos_two_mul]
  ring

/-- Kronecker's interval theorem. Each root of a monic integer polynomial
with spectrum in [-2,2] is the sum of a root of unity and its inverse. -/
theorem kronecker_interval (p : ℤ[X]) (hm : p.Monic) {x : ℂ} (hx : aeval x p = 0)
    (bound : ∀ z : ℂ, aeval z p = 0 → ∃ t : ℝ, -2 ≤ t ∧ t ≤ 2 ∧ z = (t : ℂ)) :
    ∃ q : ℂ, IsOfFinOrder q ∧ x = q + q⁻¹ := by
  obtain ⟨t,lo,hi,rfl⟩ := bound x hx
  obtain ⟨q,qn,_,eq⟩ := exists_circlePoint (t := t + 2) (by linarith) (by linarith)
  push_cast at eq
  have it : IsIntegral ℤ (t : ℂ) := ⟨p,hm,hx⟩
  have iq : IsIntegral ℤ q := integral_of_circleValue qn (eq.symm ▸ it.add (by simpa using isIntegral_natCast (R := ℤ) (B := ℂ) 2))
  unfold circleValue at eq
  have qt := add_right_cancel eq
  let K := ℚ⟮q⟯
  let Q : K := AdjoinSimple.gen ℚ q
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional (iq.tower_top (A := ℚ))
  let : NumberField K := {}
  have iQ : IsIntegral ℤ Q := (isIntegral_algebraMap_iff (A := K) (B := ℂ)).mp iq
  have nQ : Q ≠ 0 := fun e => qn (by change (Q : ℂ) = 0; rw [e]; rfl)
  let y := Q + Q⁻¹
  have py : aeval y p = 0 := by
    apply (algebraMap K ℂ).injective
    have h : algebraMap K ℂ y = q + q⁻¹ := by rw [show y = Q + Q⁻¹ from rfl,map_add,map_inv₀]; rfl
    rw [← aeval_algebraMap_apply,h,qt,hx,map_zero]
  obtain ⟨m,pos,h⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ nQ iQ (fun φ => by
    have e := aeval_algHom_apply φ.toIntAlgHom y p
    change aeval (φ y) p = φ (aeval y p) at e
    rw [py,map_zero] at e
    obtain ⟨r,hr,hr',ev⟩ := bound _ e
    apply le_of_eq
    apply norm_one_of_circleValue ((map_ne_zero φ).mpr nQ) (t := r + 2) (by linarith) (by linarith)
    simp only [y,map_add,map_inv₀] at ev
    simp [circleValue,ev])
  refine ⟨q,isOfFinOrder_iff_pow_eq_one.mpr ⟨m,pos,?_⟩,qt.symm⟩
  have mapped := congrArg (algebraMap K ℂ) h
  rw [map_pow,map_one] at mapped
  exact mapped

end CatLib
