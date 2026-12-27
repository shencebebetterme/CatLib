/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Models.SlTwo.CombTiles
public import CatLib.LinearAlgebra.KernelPigeonhole
public import CatLib.NumberTheory.CyclicExpansion.Banded

/-! # A density criterion from kernels on limit vectors
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Comb
open scoped LaurentPolynomial
open BandedFamily CyclicExpansion Polynomial Finset Module

variable {g j : ℕ}

/-- Products of binomials at signs divide a power of `X ^ (2 * N) - 1`. -/
theorem prod_binomials_dvd {R : Type*} [Field R] (N : ℕ) : ∀ es : List ℤ,
    (es.map fun z : ℤ => (X : R[X]) ^ N - C ((-1 : R) ^ (z * (N : ℤ)))).prod ∣
      (X ^ (2 * N) - 1) ^ es.length
  | [] => by simp
  | z :: es => by
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine mul_dvd_mul ⟨X ^ N + C ((-1 : R) ^ (z * (N : ℤ))), ?_⟩ (prod_binomials_dvd N es)
    have h : ((-1 : R) ^ (z * (N : ℤ))) * (-1 : R) ^ (z * (N : ℤ)) = 1 := by
      rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
    have h' := congrArg (C : R → R[X]) h
    rw [map_mul, map_one] at h'
    rw [pow_mul']
    linear_combination h'

/-- A linear map to a bounded space of vacuum states detects the kernel
of powers of the return operator in the span of the limit vectors. -/
structure DetectsPeriodicKernel {W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (Λ : W →ₗ[ℂ] V)
    (e : (CombIndex g → ℤ) → Fin (j+1) → W) (U : Module.End ℂ W) (w b : ℕ) : Prop where
  detects : ∀ N > 0, ∀ m : ℕ, ∀ y ∈ Submodule.span ℂ (Set.range (Function.uncurry e)),
    ((U ^ N - 1) ^ m) y = 0 → Λ y = 0 → y = 0
  volume : ∀ n : ℕ, ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
    finrank ℂ D ≤ ∑ a : Fin g → Fin (n+1), petalMultiplicity (2*g*n) (fun i => (a i : ℕ)) 0 ∧
    ∀ σ : CombIndex g → ℤ, IsInterior j (2*g*n+2) w σ →
      (∀ i, σ (.inl i) + b ≤ (n : ℤ)) → ∀ l, Λ (e σ l) ∈ D

/-- A rank density certificate at a singular parameter. A map detecting
periodic kernels controls their total dimension on a disjoint union of
cubes. One cube therefore realizes the required rank. -/
theorem rank_density_of_periodic_kernel {W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (hg : 2 ≤ g) (hj : Even j)
    (e : (CombIndex g → ℤ) → Fin (j+1) → W)
    (u : List (BandedFamily (CombIndex g) (Fin (j+1)) × Module.End ℂ W))
    (Λ : W →ₗ[ℂ] V) (w b : ℕ)
    (hi : ∀ r : ℕ, LinearIndepOn ℂ (Function.uncurry e)
      {x | IsInterior j r w x.1})
    (hu : ∀ p ∈ u, ∀ r σ, IsInterior j r w σ → p.1.ActsInLimit (-1) e p.2 σ)
    (hΛ : DetectsPeriodicKernel Λ e (u.map Prod.snd).prod w b)
    (P : ℤ[T;T⁻¹]) (k : ℤ) (N : ℕ) (hN : 0 < N) :
    (binomialFamily (wordFamily (u.map Prod.fst)) N (shiftedSupport P k)).HasRankDensity j := by
  classical
  apply rank_density_of_limit u (-1) e
  intro ε hε L₀
  let L := L₀ + 1
  have hL : 0 < L := Nat.succ_pos _
  let es := shiftedSupport P k
  set R := (es.length + 1) * (N + 1) * wordRadius (u.map Prod.fst)
  set R' := R + b
  obtain ⟨n, 𝒞, hdvd, hin, hcount⟩ := exists_cubes hg hj w L R' hL hε
  let cell : (CombIndex g → ℤ) → Finset ((CombIndex g → ℤ) × Fin (j + 1)) :=
    fun c => BandedFamily.cube c L ×ˢ univ
  have hself : ∀ σ : CombIndex g → ℤ, ∀ u, |σ u - σ u| ≤ (R' : ℤ) := fun σ u => by
    rw [sub_self, abs_zero]
    exact Int.natCast_nonneg _
  have hdis : (𝒞 : Set (CombIndex g → ℤ)).PairwiseDisjoint cell := fun c hc c' hc' hne => by
    refine disjoint_left.2 fun x hx hx' => hne (funext fun u => ?_)
    have h₁ := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_product.1 hx).1 u)
    have h₂ := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_product.1 hx').1 u)
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (dvd_sub (hdvd c hc u) (hdvd c' hc' u)) ?_)
    rw [abs_lt]
    omega
  set S := ⋃ c ∈ 𝒞, (↑(cell c) : Set ((CombIndex g → ℤ) × Fin (j + 1)))
  have hS : ∀ x ∈ S, IsInterior (j) (2 * g * n + 2) w x.1 ∧
      ∀ i, x.1 (.inl i) + R' ≤ (n : ℤ) := fun x hx => by
    obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.1 hx
    have hcube := (mem_product.1 hx).1
    refine ⟨(hin c hc x.1 hcube x.1 (hself x.1)).1, fun i => ?_⟩
    have h := (hin c hc x.1 hcube (Function.update x.1 (.inl i) (x.1 (.inl i) + R')) fun u =>
        ?_).2 i
    · rwa [Function.update_self] at h
    · rcases eq_or_ne u (.inl i) with rfl | hu <;> simp [*]
  let U := (u.map Prod.snd).prod
  let f := aeval U (supportPolynomial P (-1) k N)
  obtain ⟨D,hfd,hvol,hmem⟩ := hΛ.volume n
  have hlt : (finrank ℂ D : ℝ) < (1 + ε) * (L : ℝ) ^ (3*g-3) * 𝒞.card :=
    lt_of_le_of_lt (Nat.cast_le.mpr hvol) hcount
  obtain ⟨c,hc,hrank⟩ := exists_card_sub_le_finrank_span_image 𝒞 cell hdis
    (Function.uncurry e) ((hi _).mono (fun x hx => (hS x hx).1)) f Λ D
    (fun c hc x hx => by
      obtain ⟨hint, hcol⟩ := hS x (Set.mem_iUnion₂.2 ⟨c, hc, hx⟩)
      refine hmem x.1 hint (fun i => ?_) x.2
      exact le_trans (add_le_add_right (by simp [R']) _) (hcol i))
    (fun y hy hfy hΛy => by
      refine hΛ.detects (2*N) (by omega) es.length y
        (Submodule.span_mono (Set.image_subset_range _ _) hy) ?_ hΛy
      obtain ⟨q,hq⟩ := prod_binomials_dvd (R := ℂ) N es
      have hh : aeval U ((X ^ (2*N) - 1) ^ es.length : ℂ[X]) y = 0 := by
        rw [hq,mul_comm,map_mul,Module.End.mul_apply]
        change aeval U q (aeval U _ y) = 0
        unfold f at hfy
        rw [supportPolynomial_eq,Units.val_neg,Units.val_one] at hfy
        exact (congrArg _ hfy).trans (map_zero _)
      simpa [U] using hh) hlt
  refine ⟨c,L,Nat.le_succ _,fun p hp σ hσ τ hτ => hu p hp _ τ
    (hin c hc σ hσ τ fun i => (hτ i).trans (by simp [R',R,es])).1,?_⟩
  have hcard : ((cell c).card : ℝ) = ((j+1 : ℕ) : ℝ) * (L : ℝ) ^ (3*g-3) := by
    rw [card_product,card_univ,Fintype.card_fin,card_cube,card_combIndex hg]
    push_cast
    ring
  rw [card_combIndex hg]
  refine le_trans ?_ (hrank.trans (Nat.cast_le.2 (le_of_eq ?_)))
  · rw [hcard]
    push_cast
    linarith
  · refine congrArg (fun s : Set W => finrank ℂ (Submodule.span ℂ s))
      (Set.ext fun y => ⟨?_,?_⟩)
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨(⟨x.1, (mem_product.1 hx).1⟩, x.2), rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨⟨(v.1, v.2), mem_product.2 ⟨v.1.2, mem_univ _⟩⟩, rfl⟩

end CatLib.SlTwo.Comb
