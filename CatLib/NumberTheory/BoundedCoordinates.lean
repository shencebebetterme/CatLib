/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:25:01 +08:00
-/
module

public import CatLib.NumberTheory.PowerBounded
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Finite-place bounds on vectors

The last step of §8.2 of *Frobenius divisibility for fusion categories and their
module categories* (Hexagon 2612.01644v2) passes from powers of an endomorphism
to powers of a scalar. A fixed linear functional suffices for this passage.
The coordinates used for estimates may be chosen separately after extension of
scalars at each place.
-/

@[expose] public section

namespace CatLib.Frobenius

open NumberField

/-- The sequence `s` lies in a fixed finite span and admits coefficients bounded
at every finite place, with a bound depending on the place and coordinate. -/
def HasBoundedCoordinates (K : Type*) [Field K] [NumberField K]
    {E : Type*} [AddCommGroup E] [Module K E] (s : ℕ → E) : Prop :=
  ∃ (r : ℕ) (b : Fin r → E) (c : ℕ → Fin r → K),
    (∀ n, s n = ∑ i, c n i • b i) ∧
    ∀ (v : FinitePlace K) i, ∃ C : ℝ, ∀ n, v (c n i) ≤ C

/-- Any fixed linear functional is bounded on a sequence with bounded
coefficients in a fixed finite family, for any absolute value. -/
theorem bounded_functional_of_expansion {L V ι : Type*} [Field L]
    [AddCommGroup V] [Module L V] [Fintype ι]
    (w : AbsoluteValue L ℝ) (s : ℕ → V) (b : ι → V) (c : ℕ → ι → L)
    (hexp : ∀ n, s n = ∑ i, c n i • b i)
    (hb : ∀ i, ∃ C : ℝ, ∀ n, w (c n i) ≤ C) (f : V →ₗ[L] L) :
    ∃ C : ℝ, ∀ n, w (f (s n)) ≤ C := by
  choose C hC using hb
  refine ⟨∑ i, C i * w (f (b i)), fun n ↦ ?_⟩
  rw [hexp, map_sum]
  refine (w.sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_mul_of_nonneg_right (hC i n) (w.nonneg _)

/-- In orthonormal coordinates a linear operator whose entries have absolute
value at most one preserves every closed ball about zero. Thus the bound
for the initial vector holds for its whole orbit. -/
theorem bounded_coordinates_of_matrix {L V ι : Type*} [Field L]
    [AddCommGroup V] [Module L V] [Fintype ι]
    (w : AbsoluteValue L ℝ) (hu : IsNonarchimedean w)
    (b : Module.Basis ι L V) (T : V →ₗ[L] V)
    (hT : ∀ i j, w (b.repr (T (b j)) i) ≤ 1)
    (s : ℕ → V) (hs : ∀ n, s (n + 1) = T (s n))
    {C : ℝ} (hC : ∀ i, w (b.repr (s 0) i) ≤ C) :
    ∀ n i, w (b.repr (s n) i) ≤ C := by
  intro n
  induction n with
  | zero => exact hC
  | succ n ih =>
    intro i
    change w (b.coord i (s (n + 1))) ≤ C
    rw [hs, ← b.sum_repr (s n), map_sum, map_sum]
    refine (hu.apply_sum_le_sup ⟨i, Finset.mem_univ _⟩).trans
      (Finset.sup'_le _ _ fun j _ ↦ ?_)
    rw [map_smul, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right (w.nonneg _) (hT i j)).trans (ih j)

namespace HasBoundedCoordinates

variable {K : Type*} [Field K] [NumberField K]
    {E : Type*} [AddCommGroup E] [Module K E] {s : ℕ → E}

/-- Finite-place bounds are preserved by a fixed linear map. -/
theorem map {V : Type*} [AddCommGroup V] [Module K V]
    (h : HasBoundedCoordinates K s) (f : E →ₗ[K] V) :
    HasBoundedCoordinates K (fun n ↦ f (s n)) := by
  obtain ⟨r, b, c, hexp, hb⟩ := h
  exact ⟨r, fun i ↦ f (b i), c, fun n ↦ by simp only [hexp n, map_sum, map_smul], hb⟩

/-- A fixed linear functional has bounded values at each finite place. -/
theorem functional (h : HasBoundedCoordinates K s) (f : E →ₗ[K] K)
    (v : FinitePlace K) : ∃ C : ℝ, ∀ n, v (f (s n)) ≤ C := by
  obtain ⟨_, b, c, hexp, hb⟩ := h
  exact bounded_functional_of_expansion v.val s b c hexp (hb v) f

/-- A linear functional extracting the even powers of `x` from a bounded sequence
certifies the algebraic integrality of `x`. -/
theorem isIntegral_of_functional (h : HasBoundedCoordinates K s)
    (f : E →ₗ[K] K) (x : K) (hx : ∀ n : ℕ, f (s (2 * n)) = x ^ (2 * n)) :
    IsIntegral ℤ x := by
  apply isIntegral_of_bounded_even_powers
  intro v
  obtain ⟨C, hC⟩ := h.functional f v
  exact ⟨C, fun n ↦ by rw [← hx]; exact hC _⟩

variable [FiniteDimensional K E]

/-- In finite dimension, bounds on all linear functionals imply bounded
coordinates, by applying the hypothesis to the coordinate projections. -/
theorem of_forall_functional
    (h : ∀ (v : FinitePlace K) (f : E →ₗ[K] K), ∃ C : ℝ, ∀ n, v (f (s n)) ≤ C) :
    HasBoundedCoordinates K s := by
  let b := Module.finBasis K E
  exact ⟨_, b, fun n i ↦ b.repr (s n) i, fun n ↦ (b.sum_repr (s n)).symm,
    fun v i ↦ h v (b.coord i)⟩

open scoped TensorProduct

/-- The local coordinate estimate can be proved in a different basis and even
over a different valued extension `L v` for each place `v`. For example, an
orthonormal basis gives this estimate from a bound on the ultrametric norm. -/
theorem of_baseChange (L : FinitePlace K → Type*) [∀ v, Field (L v)]
    [∀ v, Algebra K (L v)] (w : ∀ v, AbsoluteValue (L v) ℝ)
    (hw : ∀ v x, w v (algebraMap K (L v) x) = v x)
    {ι : FinitePlace K → Type*} [∀ v, Fintype (ι v)]
    (b : ∀ v, Module.Basis (ι v) (L v) (L v ⊗[K] E))
    (h : ∀ v i, ∃ C : ℝ, ∀ n, w v ((b v).repr (1 ⊗ₜ[K] s n) i) ≤ C) :
    HasBoundedCoordinates K s := by
  apply of_forall_functional
  intro v f
  let g := (TensorProduct.AlgebraTensorModule.rid K (L v) (L v)).toLinearMap.comp
    (f.baseChange (L v))
  obtain ⟨C, hC⟩ := bounded_functional_of_expansion (w v)
    (fun n ↦ 1 ⊗ₜ[K] s n) (b v) (fun n i ↦ (b v).repr (1 ⊗ₜ[K] s n) i)
    (fun n ↦ ((b v).sum_repr _).symm) (h v) g
  refine ⟨C, fun n ↦ ?_⟩
  simpa [g, Algebra.smul_def, hw] using hC n

/-- To bound a linear orbit, it suffices to make its **one-step** matrix
integral in a suitable basis over a valued extension at each finite place. -/
theorem of_local_matrix (T : E →ₗ[K] E) (hs : ∀ n, s (n + 1) = T (s n))
    (L : FinitePlace K → Type*) [∀ v, Field (L v)] [∀ v, Algebra K (L v)]
    (w : ∀ v, AbsoluteValue (L v) ℝ) (hu : ∀ v, IsNonarchimedean (w v))
    (hw : ∀ v x, w v (algebraMap K (L v) x) = v x)
    {ι : FinitePlace K → Type*} [∀ v, Fintype (ι v)]
    (b : ∀ v, Module.Basis (ι v) (L v) (L v ⊗[K] E))
    (hT : ∀ v i j, w v ((b v).repr (T.baseChange (L v) (b v j)) i) ≤ 1) :
    HasBoundedCoordinates K s := by
  apply of_baseChange L w hw b
  intro v i
  let t : ℕ → L v ⊗[K] E := fun n ↦ 1 ⊗ₜ[K] s n
  have ht (n : ℕ) : t (n + 1) = T.baseChange (L v) (t n) := by
    simp only [t, hs n, LinearMap.baseChange_tmul]
  refine ⟨∑ j, w v ((b v).repr (t 0) j), fun n ↦
    bounded_coordinates_of_matrix (w v) (hu v) (b v) _ (hT v) t ht ?_ n i⟩
  exact fun j ↦ Finset.single_le_sum (fun k _ ↦ (w v).nonneg _) (Finset.mem_univ j)

/-- For the powers of an element of a finite-dimensional algebra, take
the matrix of left multiplication in the previous criterion. -/
theorem powers_of_local_matrix {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    (a : A) (L : FinitePlace K → Type*) [∀ v, Field (L v)] [∀ v, Algebra K (L v)]
    (w : ∀ v, AbsoluteValue (L v) ℝ) (hu : ∀ v, IsNonarchimedean (w v))
    (hw : ∀ v x, w v (algebraMap K (L v) x) = v x)
    {ι : FinitePlace K → Type*} [∀ v, Fintype (ι v)]
    (b : ∀ v, Module.Basis (ι v) (L v) (L v ⊗[K] A))
    (ha : ∀ v i j, w v ((b v).repr ((Algebra.lmul K A a).baseChange (L v) (b v j)) i) ≤ 1) :
    HasBoundedCoordinates K (fun n ↦ a ^ n) :=
  of_local_matrix (Algebra.lmul K A a) (fun n ↦ pow_succ' a n) L w hu hw b ha

end HasBoundedCoordinates
end CatLib.Frobenius
