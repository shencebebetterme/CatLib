/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Dimension.Perron
public import CatLib.LinearAlgebra.PositiveMatrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The Perron–Frobenius theorem for finite nonnegative matrices -/

@[expose] public section
noncomputable section
open Finset Matrix Filter Topology
open scoped ENNReal NNReal
namespace CatLib
variable {I : Type*} [Fintype I] [Nonempty I]

/-- A nonnegative matrix has a nonnegative normalized eigenvector at a real eigenvalue
dominating all complex eigenvalues. Take a compact limit of strictly positive perturbations. -/
theorem exists_nonnegative_dominant_eigenvector (A : Matrix I I ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∃ (r : ℝ) (v : I → ℝ), 0 ≤ r ∧ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
      A *ᵥ v = r • v ∧ ∀ (μ : ℂ) (w : I → ℂ), w ≠ 0 →
        A.map Complex.ofReal *ᵥ w = μ • w → ‖μ‖ ≤ r := by
  classical
  let eps (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  let B (n : ℕ) : Matrix I I ℝ := Matrix.of fun i j => A i j + eps n
  have hb n i j : 0 < B n i j := add_pos_of_nonneg_of_pos (hA i j) (by dsimp [eps]; positivity)
  choose r v hr hv he hs hbound using fun n => PositiveMatrix.exists_normalized_positive_eigenvector (B n) (hb n)
  let M := ∑ i, ∑ j, (A i j + 1)
  let K := Set.Icc (0 : ℝ) M ×ˢ (Set.Icc (0 : I → ℝ) 1 ∩ {x | ∑ i, x i = 1})
  have compact : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const))
  have mem (n : ℕ) : (r n, v n) ∈ K := by
    have eone : eps n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨⟨(hr n).le, (hbound n).trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      add_le_add_right eone _)⟩, ⟨fun i => (hv n i).le, fun i =>
        (single_le_sum (fun j _ => (hv n j).le) (mem_univ i)).trans_eq (hs n)⟩, hs n⟩
  obtain ⟨⟨s, x⟩, hx, φ, hφ, hlim⟩ := compact.tendsto_subseq mem
  have rt : Tendsto (fun n => r (φ n)) atTop (𝓝 s) := (continuous_fst.tendsto (s, x)).comp hlim
  have xt (i : I) : Tendsto (fun n => v (φ n) i) atTop (𝓝 (x i)) :=
    ((continuous_apply i).tendsto x).comp ((continuous_snd.tendsto (s, x)).comp hlim)
  have et : Tendsto (fun n => eps (φ n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨s, x, hx.1.1, hx.2.1.1, hx.2.2, funext fun i => ?_, fun μ w hn hw => ?_⟩
  · have lim : Tendsto (fun n => ∑ j, (A i j + eps (φ n)) * v (φ n) j) atTop
        (𝓝 (∑ j, A i j * x j)) :=
      tendsto_finsetSum _ fun j _ => by
        simpa using ((tendsto_const_nhds (x := A i j)).add et).mul (xt j)
    have eq n : ∑ j, (A i j + eps (φ n)) * v (φ n) j = r (φ n) * v (φ n) i := congrFun (he (φ n)) i
    change (∑ j, A i j * x j) = s * x i
    exact tendsto_nhds_unique lim (by simpa only [eq] using rt.mul (xt i))
  · apply ge_of_tendsto' rt
    intro n
    apply norm_eigenvalue_le_of_row_bound A hA (hv (φ n)) _ hn hw
    intro i
    change (∑ j, A i j * v (φ n) j) ≤ _
    rw [← show (B (φ n) *ᵥ v (φ n)) i = r (φ n) * v (φ n) i from congrFun (he (φ n)) i]
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by dsimp [eps]; positivity)) (hv _ _).le


/-- The Perron root of a strictly positive matrix has algebraic multiplicity one.
The left Perron vector annihilates the shifted operator's image and pairs positively
with the right Perron vector. Thus its one-dimensional eigenspace has no Jordan chain. -/
theorem PositiveMatrix.perron_rootMultiplicity [DecidableEq I] (A : Matrix I I ℝ)
    (ha : ∀ i j, 0 < A i j) {r : ℝ} {d : I → ℝ} (hd : ∀ i, 0 < d i)
    (ed : A *ᵥ d = r • d) : A.charpoly.rootMultiplicity r = 1 := by
  classical
  obtain ⟨s, l, _, hl, el⟩ := exists_positive_eigenvector Aᵀ (fun i j => ha j i)
  have pair : 0 < l ⬝ᵥ d := sum_pos (fun i _ => mul_pos (hl i) (hd i)) univ_nonempty
  rw [mulVec_transpose] at el
  have eval (v : I → ℝ) : l ⬝ᵥ (A *ᵥ v) = s * (l ⬝ᵥ v) := by
    rw [dotProduct_mulVec, el, smul_dotProduct, smul_eq_mul]
  have sr : s = r := by
    have h := eval d
    rw [ed, dotProduct_smul, smul_eq_mul] at h
    exact (mul_right_cancel₀ pair.ne' h).symm
  subst s
  let F : Module.End ℝ (I → ℝ) := A.toLin'
  let D := F - r • (1 : Module.End ℝ (I → ℝ))
  have applyD (v : I → ℝ) : D v = A *ᵥ v - r • v := rfl
  have kernel (v : I → ℝ) (h : D v = 0) : ∃ c : ℝ, v = c • d := by
    rw [applyD, sub_eq_zero] at h
    obtain ⟨c, hc⟩ := eigenvector_proportional A ha hd ed h
    exact ⟨c, funext hc⟩
  have step (v : I → ℝ) (h : D (D v) = 0) : D v = 0 := by
    obtain ⟨c, hc⟩ := kernel _ h
    have hz : l ⬝ᵥ D v = 0 := by rw [applyD, dotProduct_sub, dotProduct_smul, smul_eq_mul, eval, sub_self]
    rw [hc, dotProduct_smul, smul_eq_mul] at hz
    rw [hc, (mul_eq_zero.mp hz).resolve_right pair.ne', zero_smul]
  have collapse (n : ℕ) : ∀ v, (D ^ n) v = 0 → D v = 0 := by
    induction n with
    | zero => intro v h; simpa using congrArg D h
    | succ n ih =>
      intro v hv
      exact step v (ih (D v) (by simpa [pow_succ] using hv))
  have eig : F.maxGenEigenspace r = Submodule.span ℝ {d} := by
    apply le_antisymm
    · intro v hv
      obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace F r v).mp hv
      obtain ⟨c, rfl⟩ := kernel v (collapse n v hn)
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      rintro v ⟨rfl⟩
      exact Module.End.eigenspace_le_maxGenEigenspace ((Module.End.mem_eigenspace_iff).mpr ed)
  have dn : d ≠ 0 := fun h => (hd (Classical.arbitrary I)).ne' (congrFun h _)
  rw [← Matrix.charpoly_toLin' A, ← LinearMap.finrank_maxGenEigenspace_eq, show A.toLin' = F from rfl,
    eig, finrank_span_singleton dn]

/-- Subtracting the smallest diagonal entry gives a second spectral disk.
Its only point on the original peripheral circle is the positive Perron root. -/
theorem PositiveMatrix.norm_lt_perron [DecidableEq I] (A : Matrix I I ℝ) (ha : ∀ i j, 0 < A i j)
    {r : ℝ} {x : I → ℝ} (hx : ∀ i, 0 < x i) (he : A *ᵥ x = r • x)
    {μ : ℂ} {w : I → ℂ} (hμ : μ ≠ (r : ℂ)) (hw : w ≠ 0) (ew : A.map Complex.ofReal *ᵥ w = μ • w) :
    ‖μ‖ < r := by
  classical
  have le := norm_eigenvalue_le_of_positive_eigenvector A (fun i j => (ha i j).le) hx he hw ew
  by_contra! hge
  have eq := le_antisymm le hge
  obtain ⟨i, _, hmin⟩ := exists_min_image univ (fun j => A j j) univ_nonempty
  let δ := A i i
  have hp : 0 < δ := ha i i
  let B := A - δ • (1 : Matrix I I ℝ)
  have bp (j k : I) : 0 ≤ B j k := by
    by_cases h : j = k
    · subst k
      simpa [B, Matrix.one_apply, δ] using sub_nonneg.mpr (hmin j (mem_univ _))
    · simpa [B, Matrix.one_apply, h] using (ha j k).le
  have eb : B *ᵥ x = (r-δ) • x := by simp [B, sub_mulVec, he, smul_mulVec, sub_smul]
  have bc : B.map Complex.ofReal = A.map Complex.ofReal - (δ : ℂ) • (1 : Matrix I I ℂ) := by
    ext j k
    by_cases h : j = k <;> simp [B, h]
  have ec : B.map Complex.ofReal *ᵥ w = (μ - (δ : ℂ)) • w := by
    rw [bc, sub_mulVec, smul_mulVec, one_mulVec, ew, sub_smul]
  have ball := norm_eigenvalue_le_of_positive_eigenvector B bp hx eb hw ec
  have sq := sq_le_sq' (le_trans (neg_nonpos.mpr ((norm_nonneg _).trans ball)) (norm_nonneg _)) ball
  rw [Complex.sq_norm, Complex.normSq_apply] at sq
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at sq
  have main := Complex.sq_norm_sub_sq_re μ
  rw [eq] at main
  have re : μ.re = r := by
    have upper := Complex.re_le_norm μ
    rw [eq] at upper
    apply le_antisymm upper
    nlinarith
  apply hμ
  apply Complex.ext
  · simpa using re
  · simp only [Complex.ofReal_im]
    rw [re] at main
    nlinarith

omit [Nonempty I] in
private theorem complexify_mulVec_eigen (A : Matrix I I ℝ) {v : I → ℝ} {t : ℝ} (h : A *ᵥ v = t • v) :
    A.map Complex.ofReal *ᵥ (fun i => (v i : ℂ)) = (t : ℂ) • (fun i => (v i : ℂ)) := by
  ext i
  change ∑ j, (A i j : ℂ) * (v j : ℂ) = (t : ℂ) * (v i : ℂ)
  exact_mod_cast (show ∑ j, A i j * v j = t * v i from congrFun h i)

omit [Fintype I] [Nonempty I] in
private theorem complexify_ne_zero {v : I → ℝ} (hv : v ≠ 0) : (fun i => (v i : ℂ)) ≠ 0 :=
  fun h => hv (funext fun i => Complex.ofReal_eq_zero.mp (congrFun h i))

/-- EGNO 3.2.1, including algebraic simplicity and strict spectral dominance
for matrices with all entries positive. -/
theorem perronFrobenius [DecidableEq I] (A : Matrix I I ℝ) : PerronFrobeniusStatement A := by
  intro ha
  obtain ⟨r, v, hr, hv, hs, he, dom⟩ := exists_nonnegative_dominant_eigenvector A ha
  have vn : v ≠ 0 := fun h => by simp [h] at hs
  have unique (t : ℝ) (x : I → ℝ) (hx : ∀ i, 0 < x i) (ht : A *ᵥ x = t • x) : t = r := by
    have xn : x ≠ 0 := fun h => (hx (Classical.arbitrary I)).ne' (congrFun h _)
    have upper := dom (t : ℂ) _ (complexify_ne_zero xn) (complexify_mulVec_eigen A ht)
    have lower := norm_eigenvalue_le_of_positive_eigenvector A ha hx ht (complexify_ne_zero vn)
      (complexify_mulVec_eigen A he)
    rw [Complex.norm_real, Real.norm_eq_abs] at upper lower
    exact le_antisymm ((le_abs_self t).trans upper) ((le_abs_self r).trans lower)
  refine ⟨r, hr, ⟨v, vn, hv, he⟩, dom, ?_, unique⟩
  intro hp
  obtain ⟨s, x, hs, hx, eq⟩ := PositiveMatrix.exists_positive_eigenvector A hp
  obtain rfl := unique s x hx eq
  exact ⟨hs, PositiveMatrix.perron_rootMultiplicity A hp hx eq, ⟨x, hx, eq⟩,
    fun _ _ hμ hw ew => PositiveMatrix.norm_lt_perron A hp hx eq hμ hw ew⟩

omit [Nonempty I] in
/-- An eigenvalue in matrix form is exactly a point of the algebra spectrum. -/
theorem mem_spectrum_iff_mulVec_eigen {K : Type*} [Field K] [DecidableEq I]
    (A : Matrix I I K) (t : K) :
    t ∈ spectrum K A ↔ ∃ v : I → K, v ≠ 0 ∧ A *ᵥ v = t • v := by
  rw [← Matrix.spectrum_toLin' A, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv, hn⟩ := h.exists_hasEigenvector
    exact ⟨v, hn, Module.End.mem_eigenspace_iff.mp hv⟩
  · rintro ⟨v, hn, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.mpr hv, hn⟩

/-- A positive real eigenvector computes the complex spectral radius of any
nonnegative matrix, including reducible matrices. -/
theorem spectralRadius_eq_of_positive_vector (A : Matrix I I ℝ) (ha : ∀ i j, 0 ≤ A i j)
    {r : ℝ} {x : I → ℝ} (hx : ∀ i, 0 < x i) (he : A *ᵥ x = r • x) :
    (spectralRadius ℂ (A.map Complex.ofReal)).toReal = r := by
  classical
  have xn : x ≠ 0 := fun h => (hx (Classical.arbitrary I)).ne' (congrFun h _)
  have ht := complexify_mulVec_eigen A he
  have le := norm_eigenvalue_le_of_positive_eigenvector A ha hx he (complexify_ne_zero xn) ht
  have hr : 0 ≤ r := (norm_nonneg _).trans le
  have mem := (mem_spectrum_iff_mulVec_eigen (A.map Complex.ofReal) (r : ℂ)).mpr
    ⟨_, complexify_ne_zero xn, ht⟩
  let q : ℝ≥0 := ⟨r, hr⟩
  have eq : spectralRadius ℂ (A.map Complex.ofReal) = (q : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm
    · apply iSup_le
      intro z
      apply iSup_le
      intro hz
      obtain ⟨w, hn, ew⟩ := (mem_spectrum_iff_mulVec_eigen _ _).mp hz
      exact ENNReal.coe_le_coe.mpr (show ‖z‖ ≤ r from norm_eigenvalue_le_of_positive_eigenvector A ha hx he hn ew)
    · have er : ‖(r : ℂ)‖₊ = q := NNReal.eq (by change ‖(r : ℂ)‖ = r; simp [abs_of_nonneg hr])
      rw [← er]
      exact le_iSup_of_le (r : ℂ) (le_iSup_of_le mem le_rfl)
  rw [eq]
  rfl
end CatLib
