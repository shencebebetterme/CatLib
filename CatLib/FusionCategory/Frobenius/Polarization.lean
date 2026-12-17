/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:55:22 +08:00
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Symmetric polarization in coordinates

Count the words above a fixed exponent vector by expanding a power of a sum
in two ways. Equality on the diagonal determines the symmetric form by
extracting the squarefree coefficient after a linear substitution.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Polarization
open Finset MvPolynomial
variable {ι : Type*} {n : ℕ} {K : Type*} [Field K]

def content (u : Fin n → ι) : ι →₀ ℕ := ∑ i, Finsupp.single (u i) 1

@[simp] theorem degree_content (u : Fin n → ι) : (content u).degree = n := by
  simp [content, map_sum]

variable [Fintype ι] [DecidableEq ι]

theorem count_content (d : ι →₀ ℕ) (n : ℕ) :
    #{u : Fin n → ι | content u = d} =
      if d.degree = n then Nat.multinomial univ d else 0 := by
  have h : (∑ i, (X i : MvPolynomial ι ℕ)) ^ n =
      ∑ u : Fin n → ι, monomial (content u) 1 := by
    simpa [content, monomial_sum_one, X] using
      Fintype.prod_sum (fun (_ : Fin n) (i : ι) => (X i : MvPolynomial ι ℕ))
  have e := congrArg (fun g : MvPolynomial ι ℕ => g.coeff d) h
  rw [coeff_sum_X_pow_of_fintype, coeff_sum] at e
  rw [Finsupp.multinomial_of_support_subset (subset_univ _)]
  change _ = if d.sum (fun _ m => m) = n then d.multinomial else 0
  simp only [Nat.cast_id] at e
  rw [e]
  simp [coeff_monomial]

abbrev Form (K : Type*) [Field K] (ι : Type*) (n : ℕ) :=
  MultilinearMap K (fun _ : Fin n => ι → K) K

def Symmetric {V : Type*} (M : (Fin n → V) → K) : Prop :=
  ∀ (y : Fin n → V) (σ : Equiv.Perm (Fin n)), M (y ∘ σ) = M y

/-- Each ordered word receives an equal share of the monomial coefficient. -/
def polar (n : ℕ) (f : MvPolynomial ι K) : Form K ι n :=
  ∑ u : Fin n → ι,
    (f.coeff (content u) / Nat.multinomial univ (content u)) •
      (MultilinearMap.mkPiAlgebra K (Fin n) K).compLinearMap
        (fun i => LinearMap.proj (u i))

omit [DecidableEq ι] in
theorem polar_apply (f : MvPolynomial ι K) (y : Fin n → ι → K) :
    polar n f y = ∑ u : Fin n → ι,
      (f.coeff (content u) / Nat.multinomial univ (content u)) * ∏ i, y i (u i) := by
  simp [polar, _root_.sum_apply, MultilinearMap.mkPiAlgebra_apply]

omit [DecidableEq ι] in
theorem polar_symmetric (n : ℕ) (f : MvPolynomial ι K) : Symmetric (polar n f) := by
  intro y σ
  rw [polar_apply, polar_apply]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ι)) _ _ fun u => ?_
  have h : content (u ∘ σ) = content u := Equiv.sum_comp σ (fun i => Finsupp.single (u i) 1)
  change _ = (f.coeff (content (u ∘ σ)) / Nat.multinomial univ (content (u ∘ σ))) *
    ∏ i, y (σ i) (u (σ i))
  rw [h, Equiv.prod_comp σ (fun i => y i (u i))]

theorem polar_basis (f : MvPolynomial ι K) (u : Fin n → ι) :
    polar n f (fun i => Pi.single (u i) 1) =
      f.coeff (content u) / Nat.multinomial univ (content u) := by
  rw [polar_apply, Fintype.sum_eq_single u]
  · simp
  · intro v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    rw [prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi _), mul_zero]

variable [CharZero K]

theorem polar_diagonal {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) (x : ι → K) :
    polar n f (fun _ => x) = eval x f := by
  have eq : f = ∑ u : Fin n → ι, monomial (content u)
      (f.coeff (content u) / Nat.multinomial univ (content u)) := by
    ext d
    rw [coeff_sum]
    simp only [coeff_monomial, ← sum_filter]
    have e : ∀ u ∈ univ.filter (fun u : Fin n → ι => content u = d),
        f.coeff (content u) / (Nat.multinomial univ (content u) : K) =
        f.coeff d / Nat.multinomial univ d := fun u hu => by rw [(mem_filter.mp hu).2]
    rw [sum_congr rfl e, sum_const, count_content]
    split_ifs with hd
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne')]
    · rw [zero_smul, hf.coeff_eq_zero hd]
  conv_rhs => rw [eq]
  rw [map_sum, polar_apply]
  simp [content, monomial_sum_index, eval_monomial]

section Unique
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (M : MultilinearMap K (fun _ : Fin n => V) K)

/-- Substitute a linear combination into all slots. -/
def expansion (y : ι → V) : MvPolynomial ι K :=
  ∑ u : Fin n → ι, monomial (content u) (M (y ∘ u))

omit [CharZero K] [DecidableEq ι] in
theorem eval_expansion (y : ι → V) (t : ι → K) :
    eval t (expansion M y) = M (fun _ => ∑ i, t i • y i) := by
  rw [expansion, map_sum, M.map_sum (fun (_ : Fin n) (i : ι) => t i • y i)]
  refine sum_congr rfl fun u _ => ?_
  rw [M.map_smul_univ (fun i => t (u i)) (fun i => y (u i))]
  simp [content, monomial_sum_index, eval_monomial, Function.comp_def, mul_comm]

omit [CharZero K] in
theorem perm_of_content_id {u : Fin n → Fin n} (h : content u = content id) :
    ∃ σ : Equiv.Perm (Fin n), ⇑σ = u := by
  have hs : Function.Surjective u := by
    intro i
    by_contra! hmiss
    have eq := DFunLike.congr_fun h i
    simp [content, Finsupp.finsetSum_apply, Finsupp.single_apply, hmiss] at eq
  exact ⟨Equiv.ofBijective u (Finite.surjective_iff_bijective.mp hs), rfl⟩

omit [CharZero K] in
theorem coeff_expansion (hs : Symmetric M) (y : Fin n → V) :
    (expansion M y).coeff (content (id : Fin n → Fin n)) =
      (#{u : Fin n → Fin n | content u = content id} : K) * M y := by
  rw [expansion, coeff_sum]
  simp only [coeff_monomial, ← sum_filter]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨σ, rfl⟩ := perm_of_content_id (mem_filter.mp hu).2
  exact hs y σ

theorem invariant (hs : Symmetric M) (A : V →ₗ[K] V)
    (h : ∀ x : V, M (fun _ => A x) = M (fun _ => x)) (y : Fin n → V) :
    M (A ∘ y) = M y := by
  have he : expansion M (A ∘ y) = expansion M y := by
    apply MvPolynomial.funext
    intro t
    rw [eval_expansion, eval_expansion]
    simpa [map_sum, Function.comp_def] using h (∑ i, t i • y i)
  have hp : 0 < #{u : Fin n → Fin n | content u = content id} :=
    card_pos.mpr ⟨id, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr hp.ne')
  rw [← coeff_expansion M hs, ← coeff_expansion M hs, he]

end Unique
end CatLib.Frobenius.Polarization
