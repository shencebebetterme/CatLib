/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:19:28 +08:00
-/
module

public import CatLib.NumberTheory.TotalPositivity
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Sums and inverses of totally positive algebraic elements -/

@[expose] public section
noncomputable section
namespace CatLib.IsTotallyPositiveAlgebraic

variable {k : Type*} [Field k] [CharZero k] {ι : Type*} [Fintype ι] [Nonempty ι]

theorem sum {a : ι → k} (h : ∀ i, IsTotallyPositiveAlgebraic (a i)) :
    IsTotallyPositiveAlgebraic (∑ i, a i) := by
  classical
  let b (i : ι) : algebraicClosure ℚ k := ⟨a i, (h i).choose⟩
  let x := ∑ i, b i
  have hx : (x : k) = ∑ i, a i := by simp [x, b]
  have mem : (∑ i, a i) ∈ algebraicClosure ℚ k := hx ▸ x.property
  refine ⟨mem, fun σ => ?_⟩
  choose t ht eq using fun i => (h i).choose_spec σ
  refine ⟨∑ i, t i, Finset.sum_pos (fun i _ => ht i) Finset.univ_nonempty, ?_⟩
  rw [show (⟨∑ i, a i, mem⟩ : algebraicClosure ℚ k) = x from Subtype.ext hx.symm]
  simp only [x, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => eq i

theorem ne_zero {a : k} (h : IsTotallyPositiveAlgebraic a) : a ≠ 0 := by
  obtain ⟨mem,pos⟩ := h
  let σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨r,hr,eq⟩ := pos σ
  intro z
  have hz : (⟨_,mem⟩ : algebraicClosure ℚ k) = 0 := Subtype.ext z
  rw [hz, map_zero] at eq
  exact (Complex.ofReal_ne_zero.mpr hr.ne') eq.symm

/-- Taking the reciprocal preserves total positivity, over the same field. -/
theorem inv {x : k} (h : IsTotallyPositiveAlgebraic x) :
    IsTotallyPositiveAlgebraic x⁻¹ := by
  obtain ⟨hx, pos⟩ := h
  refine ⟨(algebraicClosure ℚ k).inv_mem hx, fun σ => ?_⟩
  obtain ⟨t, ht, he⟩ := pos σ
  change ∃ r : ℝ, 0 < r ∧ σ ((⟨x, hx⟩ : algebraicClosure ℚ k)⁻¹) = (r : ℂ)
  exact ⟨t⁻¹, inv_pos.mpr ht, by rw [map_inv₀, he, Complex.ofReal_inv]⟩

/-- This applies to the normalizing factors in higher state sums, even if
the simple labels at different objects have different index types. -/
theorem sum_inv_sum {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {x : ∀ i, κ i → k} (h : ∀ i j, IsTotallyPositiveAlgebraic (x i j)) :
    IsTotallyPositiveAlgebraic (∑ i, (∑ j, x i j)⁻¹) :=
  sum fun i => (sum (h i)).inv

end CatLib.IsTotallyPositiveAlgebraic
