/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Wenzl.Positivity
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

@[expose] public section
/-! # The radical of Wenzl's Markov trace

Identify the radical as a two-sided ideal, show it is stable under the
adjoint, and prove that the inclusion of any two levels reflects as well
as preserves membership. -/

namespace CatLib.HeckeAlgebra.Wenzl

open scoped ComplexConjugate ComplexOrder Real

variable {k l m n : ℕ} [NeZero l]

/-- The value on the first idempotent, written as a ratio of quantum integers. -/
theorem eta_eq_qInt (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    let d := fun j : ℕ => Real.sin (j * π / l) / Real.sin (π / l)
    eta l k = ((d (k-1) / (d 2 * d k) : ℝ) : ℂ) := by
  intro d
  have hsin : Real.sin (π / l) ≠ 0 := by
    simpa [SlTwo.Height.sn] using (SlTwo.Height.sn_pos (n := l) (a := 1)
      (by omega) (by omega)).ne'
  rw [eta, eta_eq_sin hl hk hkl]
  congr 1
  simp only [d]
  rw [Nat.cast_two, show (2 : ℝ) * π / l = 2 * (π / l) by ring, Real.sin_two_mul,
    mul_comm π ((k - 1 : ℕ) : ℝ), mul_comm π (k : ℝ)]
  field_simp

/-- At every stage the star is determined by the idempotent generators. -/
theorem eq_conjStar (hl : 3 ≤ l)
    [StarRing (HeckeAlgebra ℂ (root l - 1) (root l) n)]
    [StarModule ℂ (HeckeAlgebra ℂ (root l - 1) (root l) n)]
    (h : ∀ i : Fin (n-1), star (idem (root l) i) = idem (root l) i)
    (x : HeckeAlgebra ℂ (root l-1) (root l) n) : star x = conjStar hl n x := by
  unfold conjStar
  induction x using Induced.induction_left with
  | h1 => rw [star_one, starAnti_one]
  | hadd x y hx hy => rw [star_add, starAnti_add, hx, hy]
  | hsmul c x hx => rw [star_smul, starAnti_smul, hx]; rfl
  | hmul i x hx =>
    rw [star_mul, starAnti_mul, hx, T_eq_sub_smul_idem _ (one_add_root_ne_zero hl),
      star_sub, star_smul, star_smul, star_one, h, starAnti_sub, starAnti_smul, starAnti_smul,
      starAnti_one, starAnti_idem]
    rfl

/-- The generators are unitary. -/
theorem conjStar_T_inverse (hl : 3 ≤ l) (i : Fin (n-1)) :
    conjStar hl n (T _ _ i) * T _ _ i = 1 ∧ T _ _ i * conjStar hl n (T _ _ i) = 1 := by
  rw [conjStar, starAnti_T]
  exact ⟨starGen_mul_T _ (one_add_root_ne_zero hl) root_mul_conj i,
    T_mul_starGen (one_add_root_ne_zero hl) root_mul_conj i⟩

/-- The path representation kernel is the trace radical. -/
noncomputable def radical (hl : 3 ≤ l) (k n : ℕ) :
    TwoSidedIdeal (HeckeAlgebra ℂ (root l-1) (root l) n) :=
  TwoSidedIdeal.ker (rep hl k n)

theorem mem_radical_iff (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    {tr : Limit ℂ (root l-1) (root l) →ₗ[ℂ] ℂ}
    (ht : IsMarkovTrace (root l) tr) (hw : tr (toLimit _ _ 2 (idem (root l) 0)) = eta l k)
    (x : HeckeAlgebra ℂ (root l-1) (root l) n) :
    x ∈ radical hl k n ↔ ∀ y, tr (toLimit _ _ n (x * y)) = 0 := by
  rw [radical, TwoSidedIdeal.mem_ker, (limitTrace_iff hl hk hkl tr).1 ⟨ht, hw⟩]
  exact (trace_mul_eq_zero_iff hl hk hkl x).symm

theorem mem_radical_iff_null (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (x : HeckeAlgebra ℂ (root l-1) (root l) n) :
    x ∈ radical hl k n ↔ pathTrace hl k n (conjStar hl n x * x) = 0 :=
  (TwoSidedIdeal.mem_ker (rep hl k n)).trans (trace_starAnti_mul_self_eq_zero_iff hl hk hkl x).symm

theorem conjStar_mem_radical_iff (hl : 3 ≤ l) (x : HeckeAlgebra ℂ (root l-1) (root l) n) :
    conjStar hl n x ∈ radical hl k n ↔ x ∈ radical hl k n := by
  rw [radical, TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker, rep_starAnti,
    Matrix.conjTranspose_eq_zero]

theorem incl_mem_radical_iff (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) (hmn : m ≤ n)
    (x : HeckeAlgebra ℂ (root l-1) (root l) m) :
    incl _ _ hmn x ∈ radical hl k n ↔ x ∈ radical hl k m := by
  rw [radical, radical, TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker,
    rep_incl_eq_zero_iff hl hk hkl]

theorem trace_conjStar (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (x : HeckeAlgebra ℂ (root l-1) (root l) n) :
    pathTrace hl k n (conjStar hl n x) = conj (pathTrace hl k n x) := by
  have hd : conj (dimension l k) = dimension l k := by
    have h := (Complex.nonneg_iff.1 (dimension_pos hk hkl).le).2
    apply Complex.ext <;> simp [← h]
  simp [trace_apply, rep_starAnti, hd]

end CatLib.HeckeAlgebra.Wenzl
