/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The four-strand trace obstruction is adapted from quantum-topology 4934c65,
Lemmas/BraidRep/TemperleyLieb.lean.
-/
module

public import CatLib.FusionCategory.Braid.Kauffman
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The trace obstruction on four strands

A primitive tenth root is the one extra case that survives the trace
test on three strands. The three-dimensional Temperley–Lieb representation
on four strands detects it by a trace with a conjugate of norm greater than three.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid.Kauffman

section LinearAlgebra

variable {k : Type*} [Field k]


/-- The matrices of the three Temperley–Lieb generators on four strands in their
three-dimensional irreducible representation, for the loop value `δ`. -/
def tlMat (δ : k) : Fin 3 → Matrix (Fin 3) (Fin 3) k :=
  ![!![δ, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, δ, 1; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, δ]]

variable {H : Type*} [AddCommGroup H] [Module k H]

/-- Nine relations between three maps and three vectors, in matrix form. -/
theorem apply_eq_sum_tlMat (y : Fin 3 → H) (u : Fin 3 → H → H) (δ : k)
    (r00 : u 0 (y 0) = δ • y 0) (r01 : u 1 (y 0) = y 1) (r02 : u 2 (y 0) = 0)
    (r10 : u 0 (y 1) = y 0) (r11 : u 1 (y 1) = δ • y 1) (r12 : u 2 (y 1) = y 2)
    (r20 : u 0 (y 2) = 0) (r21 : u 1 (y 2) = y 1) (r22 : u 2 (y 2) = δ • y 2) (i b : Fin 3) :
    u i (y b) = ∑ a, tlMat δ i a b • y a := by
  fin_cases i <;> fin_cases b <;> simp [tlMat, Fin.sum_univ_three, *]

/-- An endomorphism acting on three vectors by a matrix is intertwined with the matrix by the
linear combination map of the vectors. -/
theorem comp_linearCombination (y : Fin 3 → H) (T : Module.End k H)
    (N : Matrix (Fin 3) (Fin 3) k) (h : ∀ b, T (y b) = ∑ a, N a b • y a) :
    T ∘ₗ Fintype.linearCombination k y = Fintype.linearCombination k y ∘ₗ Matrix.toLin' N := by
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul, h,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

/-- If an endomorphism of finite order is intertwined with a matrix by an injective linear map,
the matrix has finite order. -/
theorem pow_eq_one_of_comp_eq (Y : (Fin 3 → k) →ₗ[k] H) (hY : Function.Injective Y)
    (T : Module.End k H) (N : Matrix (Fin 3) (Fin 3) k) (h : T ∘ₗ Y = Y ∘ₗ Matrix.toLin' N)
    {n : ℕ} (hT : T ^ n = 1) : N ^ n = 1 := by
  have hpow : ∀ m : ℕ, (T ^ m) ∘ₗ Y = Y ∘ₗ Matrix.toLin' (N ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.toLin'_one]
      rfl
    | succ m ih =>
      rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, ih,
        LinearMap.comp_assoc, pow_succ, Matrix.toLin'_mul]
  have h1 := hpow n
  rw [hT] at h1
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_one]
  refine LinearMap.ext fun c => hY ?_
  have h2 := congrArg (fun f : (Fin 3 → k) →ₗ[k] H => f c) h1
  simpa using h2.symm

/-- Three vectors on which three endomorphisms act by the matrices `tlMat δ` are linearly
independent as soon as the first is not zero, when `δ ≠ 0` and `δ² ≠ 2`. -/
theorem injective_linearCombination {δ : k} (hδ : δ ≠ 0) (hδ2 : δ ^ 2 ≠ 2) (y : Fin 3 → H)
    (hy : y 0 ≠ 0) (u : Fin 3 → Module.End k H)
    (hrel : ∀ i b, u i (y b) = ∑ a, tlMat δ i a b • y a) :
    Function.Injective (Fintype.linearCombination k y) := by
  have r00 : u 0 (y 0) = δ • y 0 := by simpa [tlMat, Fin.sum_univ_three] using hrel 0 0
  have r01 : u 1 (y 0) = y 1 := by simpa [tlMat, Fin.sum_univ_three] using hrel 1 0
  have r02 : u 2 (y 0) = 0 := by simpa [tlMat, Fin.sum_univ_three] using hrel 2 0
  have r10 : u 0 (y 1) = y 0 := by simpa [tlMat, Fin.sum_univ_three] using hrel 0 1
  have r11 : u 1 (y 1) = δ • y 1 := by simpa [tlMat, Fin.sum_univ_three] using hrel 1 1
  have r12 : u 2 (y 1) = y 2 := by simpa [tlMat, Fin.sum_univ_three] using hrel 2 1
  have r20 : u 0 (y 2) = 0 := by simpa [tlMat, Fin.sum_univ_three] using hrel 0 2
  have r21 : u 1 (y 2) = y 1 := by simpa [tlMat, Fin.sum_univ_three] using hrel 1 2
  have r22 : u 2 (y 2) = δ • y 2 := by simpa [tlMat, Fin.sum_univ_three] using hrel 2 2
  have hy1 : y 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at r10
    exact hy r10.symm
  have hy2 : y 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at r21
    exact hy1 r21.symm
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [Fintype.linearCombination_apply, Fin.sum_univ_three] at hc
  have e0 := congrArg (u 0) hc
  have e1 := congrArg (u 1) hc
  have e2 := congrArg (u 2) hc
  simp only [map_add, map_smul, map_zero, r00, r01, r02, r10, r11, r12, r20, r21, r22,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul] at e0 e1 e2
  have f0 : c 0 * δ + c 1 = 0 := (smul_eq_zero.mp e0).resolve_right hy
  have f1 : c 0 + c 1 * δ + c 2 = 0 := (smul_eq_zero.mp e1).resolve_right hy1
  have f2 : c 1 + c 2 * δ = 0 := (smul_eq_zero.mp e2).resolve_right hy2
  have g1 : δ * (c 0 - c 2) = 0 := by linear_combination f0 - f2
  have g2 : c 0 = c 2 := sub_eq_zero.mp ((mul_eq_zero.mp g1).resolve_left hδ)
  have g3 : c 0 * (2 - δ ^ 2) = 0 := by linear_combination f1 - δ * f0 + g2
  have c0 : c 0 = 0 := (mul_eq_zero.mp g3).resolve_right (sub_ne_zero.mpr (Ne.symm hδ2))
  have c2 : c 2 = 0 := by rw [← g2, c0]
  have c1 : c 1 = 0 := by rw [c0, zero_mul, zero_add] at f0; exact f0
  funext i
  fin_cases i <;> simp [c0, c1, c2]

/-- The trace of a complex `3 × 3` matrix of finite order is a sum of three roots of unity. -/
theorem exists_trace_eq_of_pow_eq_one (M : Matrix (Fin 3) (Fin 3) ℂ) {n : ℕ}
    (h : M ^ n = 1) :
    ∃ μ₀ μ₁ μ₂ : ℂ, μ₀ ^ n = 1 ∧ μ₁ ^ n = 1 ∧ μ₂ ^ n = 1 ∧ M.trace = μ₀ + μ₁ + μ₂ := by
  have hs : M.charpoly.Splits := IsAlgClosed.splits _
  have hcard : M.charpoly.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hs, Matrix.charpoly_natDegree_eq_dim]
    simp
  obtain ⟨μ₀, μ₁, μ₂, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hroot : ∀ μ ∈ M.charpoly.roots, μ ^ n = 1 := by
    intro μ hμ
    have h1 : Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      exact (Polynomial.mem_roots'.mp hμ).2
    obtain ⟨x, hx⟩ := h1.exists_hasEigenvector
    have h2 := hx.pow_apply n
    have h3 : (Matrix.toLin' M) ^ n = 1 := by
      rw [← Matrix.toLin'_pow, h, Matrix.toLin'_one]
      rfl
    rw [h3, Module.End.one_apply] at h2
    have h4 : (1 - μ ^ n) • x = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    rcases smul_eq_zero.mp h4 with h5 | h5
    · exact (sub_eq_zero.mp h5).symm
    · exact absurd h5 hx.2
  refine ⟨μ₀, μ₁, μ₂, hroot μ₀ ?_, hroot μ₁ ?_, hroot μ₂ ?_, ?_⟩
  · rw [hroots]; simp
  · rw [hroots]; simp
  · rw [hroots]; simp
  · rw [Matrix.trace_eq_sum_roots_charpoly_of_splits hs, hroots]
    simp [add_assoc]

/-- The trace of the braid `σ₀ σ₁⁻¹ σ₂` in the three-dimensional representation. -/
theorem trace_braid_tlMat {A : k} (hA : A ≠ 0) :
    ((A • (1 : Matrix (Fin 3) (Fin 3) k) + A⁻¹ • tlMat (-(A ^ 2) - A⁻¹ ^ 2) 0) *
      (A⁻¹ • (1 : Matrix (Fin 3) (Fin 3) k) + A • tlMat (-(A ^ 2) - A⁻¹ ^ 2) 1) *
      (A • (1 : Matrix (Fin 3) (Fin 3) k) + A⁻¹ • tlMat (-(A ^ 2) - A⁻¹ ^ 2) 2)).trace =
      A * (2 - A ^ 4 - 2 * A⁻¹ ^ 4) := by
  simp [tlMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  field_simp
  ring

section RootsOfUnity

open Polynomial

/-- The cosine of `3π/5` is at most `-3/10`. -/
theorem cos_three_pi_div_five_le : Real.cos (3 * Real.pi / 5) ≤ -3 / 10 := by
  have h1 : Real.cos (3 * Real.pi / 5) = -Real.cos (2 * (Real.pi / 5)) := by
    rw [← Real.cos_pi_sub]
    congr 1
    ring
  rw [h1, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt h5
  have hs2 : (2.2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2.2 : ℝ) = Real.sqrt (2.2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

/-- The complex number `2 - ζ - 2 ζ⁻¹` has absolute value greater than `3` for
`ζ = exp (2πi · 3/10)`. -/
theorem three_lt_norm :
    3 < ‖(2 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) / (10 : ℕ))) -
      2 * (Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) / (10 : ℕ))))⁻¹‖ := by
  have harg : (2 * Real.pi * Complex.I * (((3 : ℕ) : ℂ) / ((10 : ℕ) : ℂ)) : ℂ) =
      ((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, ← Complex.exp_neg]
  have hneg : -(((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
      ((-(3 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hneg]
  set c := Real.cos (3 * Real.pi / 5) with hc
  set s := Real.sin (3 * Real.pi / 5) with hs
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hcle : c ≤ -3 / 10 := cos_three_pi_div_five_le
  have hw : (2 : ℂ) - Complex.exp (((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) -
      2 * Complex.exp (((-(3 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) =
      ⟨2 - 3 * c, s⟩ := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.re_ofNat, Complex.im_ofNat, Real.cos_neg]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.re_ofNat, Complex.im_ofNat, Real.sin_neg]
      ring
  rw [hw]
  have hsq : (3 : ℝ) ^ 2 < ‖(⟨2 - 3 * c, s⟩ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- For `A⁴` a primitive tenth root of unity, `A (2 - A⁴ - 2 A⁻⁴)` is not a sum of three roots
of unity: such a relation would persist after replacing a primitive root of unity by a power of
exponent prime to its order, which can be chosen to turn `A⁴` into `exp (2πi · 3/10)`, and then
the left-hand side has absolute value greater than `3`. -/
theorem mul_ne_add_add {A μ₀ μ₁ μ₂ : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hA : IsPrimitiveRoot (A ^ 4) 10) (h₀ : μ₀ ^ n = 1) (h₁ : μ₁ ^ n = 1) (h₂ : μ₂ ^ n = 1) :
    A * (2 - A ^ 4 - 2 * A⁻¹ ^ 4) ≠ μ₀ + μ₁ + μ₂ := by
  intro h
  have hL0 : 40 * n ≠ 0 := by omega
  have : NeZero (40 * n) := ⟨hL0⟩
  have : NeZero 10 := ⟨by norm_num⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, IsPrimitiveRoot ξ (40 * n) := ⟨_, Complex.isPrimitiveRoot_exp _ hL0⟩
  have hA40 : A ^ 40 = 1 := by
    have := hA.pow_eq_one
    rwa [← pow_mul] at this
  obtain ⟨a, -, ha⟩ := hξ.eq_pow_of_pow_eq_one (ξ := A) (by rw [pow_mul, hA40, one_pow])
  obtain ⟨m₀, -, hm₀⟩ := hξ.eq_pow_of_pow_eq_one (ξ := μ₀)
    (by rw [mul_comm, pow_mul, h₀, one_pow])
  obtain ⟨m₁, -, hm₁⟩ := hξ.eq_pow_of_pow_eq_one (ξ := μ₁)
    (by rw [mul_comm, pow_mul, h₁, one_pow])
  obtain ⟨m₂, -, hm₂⟩ := hξ.eq_pow_of_pow_eq_one (ξ := μ₂)
    (by rw [mul_comm, pow_mul, h₂, one_pow])
  have hζ' := Complex.isPrimitiveRoot_exp_of_coprime 3 10 (by norm_num) (by norm_num)
  obtain ⟨i, -, hi, hζi⟩ := (hA.isPrimitiveRoot_iff).1 hζ'
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (⟨4 * n, by ring⟩ : 10 ∣ 40 * n)
    (ZMod.unitOfCoprime i hi)
  have hjN : (v : ZMod (40 * n)).val.Coprime (40 * n) := ZMod.val_coe_unit_coprime v
  have hji : (v : ZMod (40 * n)).val ≡ i [MOD 10] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have := congrArg (fun u : (ZMod 10)ˣ => (u : ZMod 10)) hv
    simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [← this, ZMod.natCast_val]
  generalize (v : ZMod (40 * n)).val = j at hjN hji
  let P : ℤ[X] := 2 * X ^ a - X ^ (5 * a) - 2 * X ^ ((4 * (40 * n) - 3) * a) - X ^ m₀ -
    X ^ m₁ - X ^ m₂
  have hP : ∀ x : ℂ, aeval x P = 2 * x ^ a - (x ^ a) ^ 5 - 2 * (x ^ a) ^ (4 * (40 * n) - 3) -
      x ^ m₀ - x ^ m₁ - x ^ m₂ := by
    intro x
    simp only [P, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    rw [← pow_mul x a 5, ← pow_mul x a, mul_comm a 5, mul_comm a (4 * (40 * n) - 3)]
  have hy : ∀ y : ℂ, y ^ (40 * n) = 1 →
      2 * y - y ^ 5 - 2 * y ^ (4 * (40 * n) - 3) = y * (2 - y ^ 4 - 2 * y⁻¹ ^ 4) := by
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hL0] at hy
      exact zero_ne_one hy
    rw [pow_sub₀ y hy0 (by omega : 3 ≤ 4 * (40 * n)), mul_comm 4 (40 * n), pow_mul, hy, one_pow]
    field_simp
  have h0 : aeval ξ P = 0 := by
    rw [hP ξ, ha, hm₀, hm₁, hm₂, hy A (by rw [pow_mul, hA40, one_pow]), h]
    ring
  have hdvd : minpoly ℤ ξ ∣ P :=
    minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (Nat.pos_of_ne_zero hL0)) h0
  have hroot := hξ.pow_isRoot_minpoly hjN
  have h1 : aeval (ξ ^ j) P = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd
    rw [IsRoot.def, eval_map] at hroot
    have hroot' : aeval (ξ ^ j) (minpoly ℤ ξ) = 0 := hroot
    rw [hQ, map_mul, hroot', zero_mul]
  have e : ∀ (x : ℂ) (m : ℕ), ξ ^ m = x → (ξ ^ j) ^ m = x ^ j := by
    intro x m hx
    rw [← hx, ← pow_mul, ← pow_mul, mul_comm]
  rw [hP, e A a ha, e μ₀ m₀ hm₀, e μ₁ m₁ hm₁, e μ₂ m₂ hm₂,
    hy (A ^ j) (by rw [← pow_mul, mul_comm, pow_mul, pow_mul, hA40, one_pow, one_pow])] at h1
  have hAj : (A ^ j) ^ 4 = Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) / (10 : ℕ))) := by
    rw [← pow_mul, mul_comm, pow_mul, ← hζi]
    exact pow_eq_pow_of_modEq hji hA.pow_eq_one
  have hn1 : ∀ x : ℂ, x ^ n = 1 → ‖x ^ j‖ = 1 := by
    intro x hx
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hx hn, one_pow]
  have hnA : ‖A ^ j‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hA40 (by norm_num), one_pow]
  have h2 : A ^ j * (2 - (A ^ j) ^ 4 - 2 * (A ^ j)⁻¹ ^ 4) = μ₀ ^ j + μ₁ ^ j + μ₂ ^ j := by
    linear_combination h1
  have h3 := congrArg norm h2
  rw [norm_mul, hnA, one_mul, inv_pow, hAj] at h3
  have h4 : ‖μ₀ ^ j + μ₁ ^ j + μ₂ ^ j‖ ≤ 3 := by
    calc ‖μ₀ ^ j + μ₁ ^ j + μ₂ ^ j‖ ≤ ‖μ₀ ^ j‖ + ‖μ₁ ^ j‖ + ‖μ₂ ^ j‖ := norm_add₃_le
      _ = 3 := by rw [hn1 μ₀ h₀, hn1 μ₁ h₁, hn1 μ₂ h₂]; norm_num
  have h5 := three_lt_norm
  rw [h3] at h5
  exact absurd h4 (not_le.mpr h5)


end RootsOfUnity

/-- For `A⁴` a primitive tenth root of unity, `A` is not zero and the loop value
`δ = -A² - A⁻²` satisfies `δ ≠ 0`, `δ² ≠ 1` and `δ² ≠ 2`. -/
theorem loop_ne_of_isPrimitiveRoot {A : ℂ} (hA : IsPrimitiveRoot (A ^ 4) 10) :
    A ≠ 0 ∧ -(A ^ 2) - A⁻¹ ^ 2 ≠ 0 ∧ (-(A ^ 2) - A⁻¹ ^ 2) ^ 2 ≠ 1 ∧
      (-(A ^ 2) - A⁻¹ ^ 2) ^ 2 ≠ 2 := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    have h := hA.pow_eq_one
    rw [zero_pow (by norm_num), zero_pow (by norm_num)] at h
    exact zero_ne_one h
  have hsq : (-(A ^ 2) - A⁻¹ ^ 2) ^ 2 = A ^ 4 + 2 + (A ^ 4)⁻¹ := by
    field_simp
    ring
  have hndvd : ∀ m : ℕ, ¬ 10 ∣ m → (A ^ 4) ^ m ≠ 1 := fun m hm h => hm (hA.dvd_of_pow_eq_one m h)
  have hζ0 : A ^ 4 ≠ 0 := pow_ne_zero 4 hA0
  refine ⟨hA0, ?_, ?_, ?_⟩
  · intro h
    have h2 : (-(A ^ 2) - A⁻¹ ^ 2) ^ 2 = 0 := by rw [h]; ring
    rw [hsq] at h2
    refine hndvd 2 (by norm_num) ?_
    field_simp at h2
    have h3 : (A ^ 4 + 1) ^ 2 = 0 := by linear_combination h2
    have h4 : A ^ 4 + 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
    linear_combination (A ^ 4 - 1) * h4
  · intro h
    rw [hsq] at h
    refine hndvd 3 (by norm_num) ?_
    field_simp at h
    linear_combination (A ^ 4 - 1) * h
  · intro h
    rw [hsq] at h
    refine hndvd 4 (by norm_num) ?_
    field_simp at h
    linear_combination (A ^ 8 - 1) * h

/-- Products of endomorphisms intertwined with matrices are intertwined with the products. -/
theorem mul_comp_eq {H : Type*} [AddCommGroup H] [Module k H] (Y : (Fin 3 → k) →ₗ[k] H)
    {T₁ T₂ : Module.End k H} {N₁ N₂ : Matrix (Fin 3) (Fin 3) k}
    (h₁ : T₁ ∘ₗ Y = Y ∘ₗ Matrix.toLin' N₁) (h₂ : T₂ ∘ₗ Y = Y ∘ₗ Matrix.toLin' N₂) :
    (T₁ * T₂) ∘ₗ Y = Y ∘ₗ Matrix.toLin' (N₁ * N₂) := by
  rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc, h₁,
    LinearMap.comp_assoc, Matrix.toLin'_mul]

/-- **Infinite order on four strands at a tenth root of unity.** Let three endomorphisms
`u₀, u₁, u₂` of a complex vector space act on three vectors, the first of which is not zero, by
the matrices `tlMat δ` of the Temperley–Lieb generators, for the loop value `δ = -A² - A⁻²`
with `A⁴` a primitive tenth root of unity. Then no positive power of
`(A + A⁻¹ u₀) (A⁻¹ + A u₁) (A + A⁻¹ u₂)` is the identity: its trace on the span of the three
vectors is `A (2 - A⁴ - 2 A⁻⁴)`, which is not a sum of three roots of unity. -/
theorem pow_ne_one_of_tlMat {H : Type*} [AddCommGroup H] [Module ℂ H] {A : ℂ}
    (hA : IsPrimitiveRoot (A ^ 4) 10) (y : Fin 3 → H) (hy : y 0 ≠ 0)
    (u : Fin 3 → Module.End ℂ H)
    (hrel : ∀ i b, u i (y b) = ∑ a, tlMat (-(A ^ 2) - A⁻¹ ^ 2) i a b • y a) {n : ℕ}
    (hn : n ≠ 0) :
    ((A • 1 + A⁻¹ • u 0) * (A⁻¹ • 1 + A • u 1) * (A • 1 + A⁻¹ • u 2)) ^ n ≠ 1 := by
  intro hT
  obtain ⟨hA0, hδ, -, hδ2⟩ := loop_ne_of_isPrimitiveRoot hA
  have hY := injective_linearCombination hδ hδ2 y hy u hrel
  have hgen : ∀ (a b : ℂ) (i : Fin 3), (a • 1 + b • u i) ∘ₗ Fintype.linearCombination ℂ y =
      Fintype.linearCombination ℂ y ∘ₗ
        Matrix.toLin' (a • 1 + b • tlMat (-(A ^ 2) - A⁻¹ ^ 2) i) := by
    intro a b i
    rw [map_add, map_smul, map_smul, Matrix.toLin'_one, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul,
      comp_linearCombination y (u i) _ (hrel i)]
    rfl
  have hM := pow_eq_one_of_comp_eq _ hY _ _
    (mul_comp_eq _ (mul_comp_eq _ (hgen A A⁻¹ 0) (hgen A⁻¹ A 1)) (hgen A A⁻¹ 2)) hT
  obtain ⟨μ₀, μ₁, μ₂, h₀, h₁, h₂, htr⟩ := exists_trace_eq_of_pow_eq_one _ hM
  rw [trace_braid_tlMat hA0] at htr
  exact mul_ne_add_add hn hA h₀ h₁ h₂ htr


end LinearAlgebra

end CatLib.ArtinBraid.Kauffman
