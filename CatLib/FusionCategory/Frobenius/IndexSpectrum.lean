/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 09:50:12 +08:00
-/
module

public import CatLib.FusionRing.Dimension.SmallDimensions
public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # The small-index argument of Corollary 10.4 and Theorem 12.1

Working with the conjugates of the Perron root allows sums of indices from
unrelated rectangular matrices, without constructing Kronecker sums.
-/

@[expose] public section
noncomputable section
open Matrix Finset Polynomial IntermediateField
open scoped Classical ComplexOrder
namespace CatLib.Frobenius

/-- A positive algebraic integer dominating its nonnegative conjugates. -/
structure IndexSpectrum (q : ℝ) : Prop where
  pos : 0 < q
  integral : IsIntegral ℤ q
  conjugates : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ q ∧ σ (q : ℂ) = (t : ℂ)

namespace IndexSpectrum
variable {q r : ℝ}

theorem add (h : IndexSpectrum q) (k : IndexSpectrum r) : IndexSpectrum (q + r) := by
  refine ⟨add_pos h.pos k.pos, h.integral.add k.integral, fun σ => ?_⟩
  obtain ⟨s, hs, es, gs⟩ := h.conjugates σ
  obtain ⟨t, ht, et, gt⟩ := k.conjugates σ
  exact ⟨s + t, add_nonneg hs ht, add_le_add es et, by simp [gs, gt]⟩

theorem sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (h : ∀ i ∈ s, IndexSpectrum (f i)) : IndexSpectrum (∑ i ∈ s, f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (by simp)
  | cons i s hi hs ih =>
    rw [sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- Formula (10.8), including the lower bound on the Coxeter number. -/
theorem jones (h : IndexSpectrum q) (small : q < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ q = 4 * Real.cos (Real.pi / n) ^ 2 := by
  let x : ℂ := q
  have hi : IsIntegral ℤ x := (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr h.integral
  have a := hi.tower_top (A := ℚ)
  let : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional a
  have bound (z : ℂ) (hz : aeval z (minpoly ℤ x) = 0) :
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ q ∧ z = (t : ℂ) := by
    have hz' : aeval z (minpoly ℚ x) = 0 := by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, aeval_map_algebraMap, hz]
    let y : {z // z ∈ (minpoly ℚ x).aroots ℂ} := ⟨z, mem_aroots.mpr ⟨minpoly.ne_zero a, hz'⟩⟩
    obtain ⟨σ, he⟩ := extend_complex_embedding ℚ⟮x⟯ ((algHomAdjoinIntegralEquiv ℚ a).symm y)
    have e : σ x = z := (he (AdjoinSimple.gen ℚ x)).trans
      (algHomAdjoinIntegralEquiv_symm_apply_gen ℚ a y)
    rw [← e]
    exact h.conjugates σ
  obtain ⟨n, hn, e⟩ := kronecker_max_root _ (minpoly.monic hi) h.pos.le small
    (minpoly.aeval ℤ x) bound
  rcases hn.eq_or_lt with eq | lt
  · subst n
    norm_num [Real.cos_pi_div_two] at e
    exact (h.pos.ne' e).elim
  exact ⟨n, lt, by rw [e]; ring⟩

theorem gap (h : IndexSpectrum q) : q = 1 ∨ 2 ≤ q := by
  by_cases hq : q < 4
  · obtain ⟨n, hn, rfl⟩ := h.jones hq
    rcases hn.eq_or_lt with eq | lt
    · subst n
      left
      norm_num [Real.cos_pi_div_three]
    right
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n from lt)
    have le := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ Real.pi / n by positivity)
      (show Real.pi / 4 ≤ Real.pi by linarith [Real.pi_pos])
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn')
    rw [Real.cos_pi_div_four] at le
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact .inr (by linarith)

/-- A rectangular nonnegative integral matrix with a strictly positive left-side
Gram eigenvector. Neither irreducibility nor a square inclusion matrix is needed. -/
theorem of_gram {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (M : Matrix ι κ ℤ) (hm : ∀ i j, 0 ≤ M i j) (hq : 0 < q)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : let R := M.map (Int.castRingHom ℝ)
          R *ᵥ (Rᵀ *ᵥ v) = q • v) : IndexSpectrum q := by
  let G := M * Mᵀ
  let P := G.map (Int.castRingHom ℝ)
  have ev : P *ᵥ v = q • v := by
    simpa only [P, G, Matrix.map_mul, Matrix.transpose_map, ← mulVec_mulVec] using he
  have pn (i j : ι) : 0 ≤ P i j := by
    change 0 ≤ ((G i j : ℤ) : ℝ)
    exact_mod_cast (show 0 ≤ G i j from sum_nonneg fun k _ => mul_nonneg (hm i k) (hm j k))
  have vn : v ≠ 0 := fun e => (hv (Classical.arbitrary ι)).ne' (congrFun e _)
  have root := (PositiveBasis.spectrum_integer_matrix G q).mp
    ((mem_spectrum_iff_mulVec_eigen P q).mpr ⟨v, vn, ev⟩)
  refine ⟨hq, ⟨_, G.charpoly_monic, root⟩, fun σ => ?_⟩
  let z := σ (q : ℂ)
  have hz : aeval z G.charpoly = 0 := by
    let f := (σ.toAlgHom.restrictScalars ℤ).comp (IsScalarTower.toAlgHom ℤ ℝ ℂ)
    change aeval (f q) G.charpoly = 0
    rw [aeval_algHom_apply, root, map_zero]
  let A := M.map (Int.castRingHom ℂ)
  let Z := G.map (Int.castRingHom ℂ)
  have tr : Mᵀ.map (Int.castRingHom ℂ) = Aᴴ := by ext; simp [A]
  have gram : Z = A * Aᴴ := by simp only [Z, G, Matrix.map_mul, tr, A]
  have ps : Z.PosSemidef := gram ▸ posSemidef_self_mul_conjTranspose A
  have spec : z ∈ spectrum ℂ Z := (PositiveBasis.spectrum_integer_matrix G z).mpr hz
  obtain ⟨w, hw, ew⟩ := (mem_spectrum_iff_mulVec_eigen Z z).mp spec
  have cm : P.map Complex.ofReal = Z := by ext; simp [P, Z]
  have bd := norm_eigenvalue_le_of_positive_eigenvector P pn hv ev hw (cm.symm ▸ ew)
  rw [ps.isHermitian.spectrum_eq_image_range] at spec
  obtain ⟨j, ej⟩ : ∃ j, (ps.isHermitian.eigenvalues j : ℂ) = z := by simpa using spec
  refine ⟨_, ps.eigenvalues_nonneg j, ?_, ej.symm⟩
  rwa [← ej, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ps.eigenvalues_nonneg j)] at bd

end IndexSpectrum
end CatLib.Frobenius
