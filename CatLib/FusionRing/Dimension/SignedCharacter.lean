/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:45:14 +08:00
-/
module

public import CatLib.FusionRing.Dimension.Perron
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! # Signed fusion characters at integral global dimension -/

@[expose] public section
noncomputable section
namespace CatLib.SignedDimension
open scoped BigOperators
variable {ι : Type*} [Fintype ι]
  (N : ι → ι → ι → ℕ) (s : ι → ι → ι → ℤ) (d : ι → ℝ)
  (bound : ∀ i j k, |s i j k| ≤ (N i j k : ℤ))
  (pos : ∀ i, 0 < d i)
  (prod : ∀ i j, d i * d j = ∑ k, (N i j k : ℝ) * d k)

include N s d bound pos prod in
/-- Entrywise domination of a signed character by the positive dimension character. -/
theorem norm_le (v : ι → ℂ) (unit : ∃ i, v i ≠ 0)
    (mult : ∀ i j, v i * v j = ∑ k, (s i j k : ℂ) * v k) (i : ι) :
    ‖v i‖ ≤ d i := by
  classical
  obtain ⟨u,hu⟩ := unit
  let : Nonempty ι := ⟨u⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖ / d k) Finset.univ_nonempty
  let c := ‖v j‖ / d j
  have hc : 0 < c := (div_pos (norm_pos_iff.mpr hu) (pos u)).trans_le (hj u (Finset.mem_univ _))
  have cj : c * d j = ‖v j‖ := div_mul_cancel₀ _ (pos j).ne'
  have est : ‖v i‖ * ‖v j‖ ≤ d i * ‖v j‖ := calc
    _ = ‖∑ k, (s i j k : ℂ) * v k‖ := by rw [← mult, norm_mul]
    _ ≤ ∑ k, ‖(s i j k : ℂ) * v k‖ := norm_sum_le _ _
    _ ≤ ∑ k, c * ((N i j k : ℝ) * d k) := by
      apply Finset.sum_le_sum
      intro k _
      have hb : ‖(s i j k : ℂ)‖ ≤ (N i j k : ℝ) := by
        rw [show (s i j k : ℂ) = ((s i j k : ℝ) : ℂ) by norm_cast, Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast bound i j k
      have hv : ‖v k‖ ≤ c * d k := (div_le_iff₀ (pos k)).mp (hj k (Finset.mem_univ _))
      rw [norm_mul]
      calc _ ≤ (N i j k : ℝ) * (c * d k) := mul_le_mul hb hv (norm_nonneg _) (Nat.cast_nonneg _)
           _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum, ← prod, ← cj]; ring
  exact le_of_mul_le_mul_right est (cj ▸ mul_pos hc (pos j))

include N s d bound pos prod in
/-- When the global dimension is an integer, integrality of the global dimension
quotient forces every real simple dimension to attain its Perron bound. -/
theorem abs_eq_of_integral_quotient (a : ι → ℝ) (u : ι) (hu : a u = 1)
    (mult : ∀ i j, a i * a j = ∑ k, (s i j k : ℝ) * a k)
    (ints : ∀ i, IsIntegral ℤ (a i : ℂ))
    (z : ℤ) (integer : ∑ i, d i ^ 2 = (z : ℝ))
    (quotient : IsIntegral ℤ (((∑ i, a i ^ 2) / (z : ℝ) : ℝ) : ℂ)) :
    ∀ i, |a i| = d i := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range (fun i => (a i : ℂ)))
  let v (i : ι) : K := ⟨a i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (ints i).tower_top (A := ℚ))
  let : NumberField K := {to_finiteDimensional := inferInstance}
  have vu : v u = 1 := by apply Subtype.ext; simp [v,hu]
  have vm (i j : ι) : v i * v j = ∑ k, (s i j k : K) * v k := by
    apply (algebraMap K ℂ).injective
    simp only [map_mul,map_sum,map_intCast]
    change (a i : ℂ) * a j = ∑ k, (s i j k : ℂ) * a k
    exact_mod_cast mult i j
  have emb (φ : K →+* ℂ) : ∀ i, ‖φ (v i)‖ ≤ d i := by
    apply norm_le N s d bound pos prod (fun i => φ (v i)) ⟨u,by simp [vu]⟩
    intro i j
    simpa using congrArg φ (vm i j)
  have za : 0 < (z : ℝ) := by
    rw [← integer]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨u,Finset.mem_univ _,sq_pos_of_pos (pos _)⟩
  have pa : 0 < ∑ i, a i ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨u,Finset.mem_univ _,by simp [hu]⟩
  let q : K := (∑ i, v i ^ 2) / (z : K)
  let r : ℝ := (∑ i, a i ^ 2) / (z : ℝ)
  have val : algebraMap K ℂ q = (r : ℂ) := by
    simp only [q,r,map_div₀,map_sum,map_pow,map_intCast,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_pow,Complex.ofReal_intCast]
    rfl
  have hn : q ≠ 0 := fun h => (Complex.ofReal_ne_zero.mpr (div_pos pa za).ne') (val ▸ by rw [h,map_zero])
  have iq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (A := K) (B := ℂ)).mp (val ▸ quotient)
  have ball (φ : K →+* ℂ) : ‖φ q‖ ≤ 1 := by
    rw [show φ q = (∑ i, φ (v i) ^ 2) / (z : ℂ) by simp [q], norm_div]
    have normz : ‖(z : ℂ)‖ = (z : ℝ) := by
      rw [show (z : ℂ) = ((z : ℝ) : ℂ) by norm_cast, Complex.norm_real,Real.norm_eq_abs,abs_of_pos za]
    rw [normz,div_le_one za,← integer]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (emb φ i) _)
  obtain ⟨n,hnpos,hnpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hn iq ball
  have pr : (r : ℂ) ^ n = 1 := by rw [← val,← map_pow,hnpow,map_one]
  have pr' : r ^ n = 1 := by exact_mod_cast pr
  have one : r = 1 := by
    apply (pow_left_inj₀ (div_pos pa za).le (by positivity : (0 : ℝ) ≤ 1) hnpos.ne').mp
    simpa using pr'
  have eq : ∑ i, a i ^ 2 = ∑ i, d i ^ 2 := by
    rw [integer]; exact (div_eq_one_iff_eq za.ne').mp one
  have absle (i : ι) : |a i| ≤ d i := by
    simpa [v,Complex.norm_real,Real.norm_eq_abs] using emb (algebraMap K ℂ) i
  intro i
  have le (j : ι) : a j ^ 2 ≤ d j ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (absle j) _
  have sq := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp eq i (Finset.mem_univ _)
  rw [← sq_abs] at sq
  nlinarith [abs_nonneg (a i), pos i]

include bound pos prod in
/-- A real signed character which attains the Perron bound determines a sign
on every basis vector. With these signs all the fusion coefficients are positive. -/
theorem resign_of_abs_eq (a : ι → ℝ) (saturated : ∀ i, |a i| = d i)
    (mult : ∀ i j, a i * a j = ∑ k, (s i j k : ℝ) * a k) :
    ∃ b : ι → Bool, ∀ i j k,
      (((if b i then -1 else 1) * (if b j then -1 else 1) *
        (if b k then -1 else 1)) * s i j k : ℤ) = N i j k := by
  classical
  let b (i : ι) : Bool := decide (a i < 0)
  let r (i : ι) : ℤ := if b i then -1 else 1
  have val (i : ι) : (r i : ℝ) * d i = a i := by
    rw [← saturated]
    by_cases h : a i < 0
    · simp [r,b,h,abs_of_neg h]
    · simp [r,b,h,abs_of_nonneg (le_of_not_gt h)]
  have sq (i : ι) : (r i : ℝ)^2 = 1 := by cases h : b i <;> simp [r,h]
  refine ⟨b,fun i j k => ?_⟩
  let c (l : ι) := r i * r j * r l * s i j l
  have cb (l : ι) : c l ≤ (N i j l : ℤ) := by
    have ac : |c l| = |s i j l| := by
      cases h : b i <;> cases h' : b j <;> cases h'' : b l <;> simp [c,r,h,h',h'']
    exact (le_abs_self _).trans (ac ▸ bound i j l)
  have eq : ∑ l, (c l : ℝ) * d l = ∑ l, (N i j l : ℝ) * d l := calc
    _ = (r i : ℝ) * r j * ∑ l, (s i j l : ℝ) * a l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [← val l]
      dsimp [c]
      push_cast
      ring
    _ = d i * d j := by
      rw [← mult,← val i,← val j]
      linear_combination d i * d j * (r j : ℝ)^2 * sq i + d i * d j * sq j
    _ = _ := prod i j
  have le (l : ι) : (c l : ℝ) * d l ≤ (N i j l : ℝ) * d l :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast cb l) (pos l).le
  have row := (Finset.sum_eq_sum_iff_of_le (fun l _ => le l)).mp eq k (Finset.mem_univ _)
  have same := mul_right_cancel₀ (pos k).ne' row
  change c k = (N i j k : ℤ)
  exact_mod_cast same

end CatLib.SignedDimension

