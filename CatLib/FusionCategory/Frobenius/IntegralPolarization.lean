/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:57:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Polarization
public import CatLib.FusionCategory.Frobenius.PolarizationBound

/-! # Integral multilinear invariants imply integral polynomial evaluations

This is the polarization step of Lemma 5.3 for any family of linear operators
over a characteristic-zero field with a non-Archimedean absolute value.
The multilinear input tests only positive degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Polarization
open Finset MvPolynomial
open scoped NNReal

variable {ι : Type*} {K : Type*} [Field K] {w : AbsoluteValue K ℝ≥0}
    {G : Set (Module.End K (ι → K))} {x : ι → K}

theorem sum_unit (hw : IsNonarchimedean w) {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, w (f i) ≤ 1) : w (∑ i ∈ s, f i) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i, hi, hi'⟩ := hw.finset_image_add_of_nonempty f hs
  exact hi'.trans (h i hi)

theorem pow_coeff (hw : IsNonarchimedean w) {f : MvPolynomial ι K}
    (h : ∀ d, w (f.coeff d) ≤ 1) (m : ℕ) :
    ∀ d, w ((f ^ m).coeff d) ≤ 1 := by
  classical
  induction m with
  | zero =>
    intro d
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ m ih =>
    intro d
    rw [pow_succ, coeff_mul]
    apply sum_unit hw
    intro z _
    rw [map_mul]
    exact mul_le_one' (ih _) (h _)

variable [Fintype ι] [CharZero K]

theorem eval_component_smul (f : MvPolynomial ι K) (n : ℕ) (t : K) (x : ι → K) :
    eval (t • x) (homogeneousComponent n f) = t ^ n * eval x (homogeneousComponent n f) := by
  classical
  have h := homogeneousComponent_isHomogeneous n f
  rw [← polar_diagonal h, ← polar_diagonal h]
  simpa using (polar n (homogeneousComponent n f)).map_smul_univ
    (fun _ => t) (fun _ => x)

/-- Restrict to the scalar line through each vector, then extract coefficients. -/
theorem component_invariant {f : MvPolynomial ι K} {A : Module.End K (ι → K)}
    (h : ∀ y, eval (A y) f = eval y f) (n : ℕ) (hn : n ∈ range (f.totalDegree + 1))
    (y : ι → K) :
    eval (A y) (homogeneousComponent n f) = eval y (homogeneousComponent n f) := by
  let P (z : ι → K) := ∑ m ∈ range (f.totalDegree + 1),
    Polynomial.monomial m (eval z (homogeneousComponent m f))
  have he (z : ι → K) (t : K) : (P z).eval t = eval (t • z) f := by
    conv_rhs => rw [← sum_homogeneousComponent f]
    simp [P, Polynomial.eval_finsetSum, eval_component_smul, mul_comm]
  have eq : P (A y) = P y := by
    apply Polynomial.funext
    intro t
    rw [he, he, ← map_smul, h]
  have hc := congrArg (fun q : Polynomial K => q.coeff n) eq
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn] using hc

variable [DecidableEq ι]

/-- The input supplied by integral spanning of the commutant by contractions. -/
def MultilinearTest (w : AbsoluteValue K ℝ≥0) (G : Set (Module.End K (ι → K)))
    (x : ι → K) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ M : Form K ι n,
    (∀ A ∈ G, ∀ y, M (A ∘ y) = M y) →
    (∀ u : Fin n → ι, w (M (fun i => Pi.single (u i) 1)) ≤ 1) →
    w (M (fun _ => x)) ≤ 1

theorem integral_homogeneous (hw : IsNonarchimedean w) {p : ℕ} (hp : p.Prime) (hwp : w p < 1)
    (ht : MultilinearTest w G x) {f : MvPolynomial ι K} {e : ℕ} (he : 0 < e)
    (hf : f.IsHomogeneous e) (hc : ∀ d, w (f.coeff d) ≤ 1)
    (hi : ∀ A ∈ G, ∀ y, eval (A y) f = eval y f) : w (eval x f) ≤ 1 := by
  apply of_log_loss hp (Fintype.card ι) he
  intro m hm
  have hdeg : (f ^ m).IsHomogeneous (m * e) := by rw [mul_comm]; exact hf.pow m
  let c := (p : K) ^ (Fintype.card ι * Nat.log p (m * e))
  rw [← map_pow, ← polar_diagonal hdeg]
  apply ht (m * e) (Nat.mul_pos hm he) (c • polar (m * e) (f ^ m))
  · intro A hA y
    simp only [_root_.smul_apply]
    rw [invariant _ (polar_symmetric _ _) A _ y]
    intro z
    rw [polar_diagonal hdeg, polar_diagonal hdeg, map_pow, map_pow, hi A hA]
  · intro u
    rw [_root_.smul_apply, smul_eq_mul, polar_basis]
    have h := clear_multinomial hw hp hwp univ (content u)
      (pow_coeff hw hc m (content u))
    rw [← Finsupp.degree_eq_sum, degree_content, card_univ] at h
    exact h

/-- No condition on the degree of the invariant polynomial or on the dimension. -/
theorem integral_invariant (hw : IsNonarchimedean w) {p : ℕ} (hp : p.Prime) (hwp : w p < 1)
    (ht : MultilinearTest w G x) {f : MvPolynomial ι K}
    (hc : ∀ d, w (f.coeff d) ≤ 1) (hi : ∀ A ∈ G, ∀ y, eval (A y) f = eval y f) :
    w (eval x f) ≤ 1 := by
  rw [← sum_homogeneousComponent f, map_sum]
  apply sum_unit hw
  intro n hn
  rcases n.eq_zero_or_pos with rfl | he
  · rw [homogeneousComponent_zero, eval_C]
    exact hc _
  apply integral_homogeneous hw hp hwp ht he (homogeneousComponent_isHomogeneous n f)
  · intro d
    rw [coeff_homogeneousComponent]
    split
    · exact hc _
    · simp
  · intro A hA
    exact component_invariant (hi A hA) n hn

end CatLib.Frobenius.Polarization
