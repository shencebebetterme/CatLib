/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GoldenRatio
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Dimension obstructions in the rank-twenty-four dual

In Theorem 3.1 of *The Morita class of the Fibonacci Hecke category of type A3*,
two proposed decompositions of `x ⊗ xᘁ` fail by comparing coefficients in
the basis `1, φ`. A linear inequality on the coefficients is enough in each case.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory
open scoped goldenRatio

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- If the dimensions of the nonunit constituents of `x ⊗ xᘁ` belong to an
additive submonoid, so does `FPdim(x)² - 1`. The removed unit occurs once
by rigidity and Schur's lemma. -/
theorem adjoint_dimension_mem (x : SimpleClass C) (M : AddSubmonoid ℝ)
    (mem : ∀ i : SimpleClass C, i ≠ fusionUnitClass k →
      0 < fusionMultiplicity k x.rep (x.repᘁ) i.rep → fusionFPDim k i.rep ∈ M) :
    fusionFPDim k x.rep ^ 2 - 1 ∈ M := by
  classical
  let := SimpleClass.fintype k C
  let u := fusionUnitClass (C := C) k
  let m (i : SimpleClass C) := Module.finrank k (i.rep ⟶ x.rep ⊗ (x.repᘁ : C))
  have mu : m u = 1 := by
    dsimp only [m, u]
    rw [(Linear.homCongr k (fusionUnitClassRepIso k) (Iso.refl _)).finrank_eq,
      ← (tensorRightHomLinearEquiv k (𝟙_ C) x.rep (x.repᘁ : C) x.rep).finrank_eq,
      (Linear.homCongr k (λ_ x.rep) (Iso.refl _)).finrank_eq, finrank_endomorphism_simple_eq_one k]
  have du : fusionFPDim k u.rep = 1 :=
    (fusionFPDim_iso k (fusionUnitClassRepIso k)).trans (fusionFPDim_unit k)
  have total : fusionFPDim k x.rep ^ 2 = ∑ i, (m i : ℝ) * fusionFPDim k i.rep := by
    have h := fusionFPDim_sum_simples k (x.rep ⊗ (x.repᘁ : C))
    rw [fusionFPDim_tensor, fusionFPDim_dual_rep, ← sq] at h
    exact h
  rw [total, ← Finset.sum_erase_add _ _ (Finset.mem_univ u), mu, du, Nat.cast_one,
    one_mul, add_sub_cancel_right]
  apply M.sum_mem
  intro i hi
  rcases Nat.eq_zero_or_pos (m i) with hz | hp
  · simp [hz]
  rw [← nsmul_eq_mul]
  exact M.nsmul_mem (mem i (Finset.ne_of_mem_erase hi) hp) _

/-- The set of `a + bφ` with natural coefficients satisfying `ua + vb ≥ 0`. -/
private def region (u v : ℤ) : AddSubmonoid ℝ where
  carrier := {d | ∃ a b : ℕ, d = a + b * φ ∧ 0 ≤ u * a + v * b}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl, h⟩ ⟨c, d, rfl, g⟩
    refine ⟨a+c, b+d, ?_, ?_⟩
    · push_cast
      ring
    · push_cast
      linarith

private theorem region_bound {u v : ℤ} {a b : ℕ}
    (h : (a : ℝ) + b * φ ∈ region u v) : 0 ≤ u * a + v * b := by
  obtain ⟨c,d,eq,bound⟩ := h
  obtain ⟨rfl,rfl⟩ := GoldenRatio.coeff_nat eq
  exact bound

/-- Theorem 3.1, the proposed profile with no simple of dimension `φ`.
All allowed nonunit dimensions `a + bφ` satisfy `3a ≤ 2b`. A simple of
dimension `2φ` would give a residual dimension `3 + 4φ`, violating the bound. -/
theorem no_twice_golden_of_profile (x : SimpleClass C)
    (profile : ∀ i : SimpleClass C, i ≠ fusionUnitClass k →
      let d := fusionFPDim k i.rep
      d = 2*φ ∨ d = 1 + 2*φ ∨ d = 2 + 3*φ ∨ d = 3 + 5*φ ∨ d = 4 + 6*φ) :
    fusionFPDim k x.rep ≠ 2*φ := by
  intro hx
  have h : fusionFPDim k x.rep ^ 2 - 1 ∈ region (-3) 2 := by
    apply adjoint_dimension_mem k x
    intro i hi _
    rcases profile i hi with d | d | d | d | d
    · exact ⟨0,2, by norm_num; exact d, by decide⟩
    · exact ⟨1,2, by norm_num; exact d, by decide⟩
    · exact ⟨2,3, by norm_num; exact d, by decide⟩
    · exact ⟨3,5, by norm_num; exact d, by decide⟩
    · exact ⟨4,6, by norm_num; exact d, by decide⟩
  have eq : fusionFPDim k x.rep ^ 2 - 1 = 3 + 4 * φ := by
    rw [hx, mul_pow, Real.goldenRatio_sq]
    ring
  rw [eq] at h
  have := region_bound (u := -3) (v := 2) (a := 3) (b := 4) (by norm_num; exact h)
  norm_num at this

-- Every power except φ itself satisfies b ≤ 2a. Multiplication by φ sends
-- the coefficient pair (a,b) to (b,a+b).
private theorem power_bound (n : ℕ) : ∃ a b : ℕ,
    φ ^ (n + 2) = a + b * φ ∧ a ≤ b ∧ b ≤ 2 * a := by
  induction n with
  | zero => exact ⟨1,1, by norm_num [add_comm], by decide, by decide⟩
  | succ n ih =>
    obtain ⟨a,b,h,ha,hb⟩ := ih
    refine ⟨b,a+b,?_,by omega,by omega⟩
    rw [show n + 1 + 2 = n + 2 + 1 by omega, pow_succ, h]
    push_cast
    linear_combination (b : ℝ) * Real.goldenRatio_sq

/-- Theorem 3.1, the last obstruction to type `A₂ ⊔ A₁`. If the nonunit
constituents of `z ⊗ zᘁ` have dimensions that are powers of `φ` and `z` has
dimension `φ²`, one constituent must have dimension `φ`. Otherwise all the
coefficients satisfy `b ≤ 2a`, whereas `φ⁴ - 1 = 1 + 3φ`. -/
theorem exists_golden_constituent (z : SimpleClass C)
    (hz : fusionFPDim k z.rep = φ ^ 2)
    (powers : ∀ i : SimpleClass C, i ≠ fusionUnitClass k →
      0 < fusionMultiplicity k z.rep (z.repᘁ) i.rep →
      ∃ n : ℕ, fusionFPDim k i.rep = φ ^ n) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass k ∧
      0 < fusionMultiplicity k z.rep (z.repᘁ) i.rep ∧ fusionFPDim k i.rep = φ := by
  by_contra missing
  have h : fusionFPDim k z.rep ^ 2 - 1 ∈ region 2 (-1) := by
    apply adjoint_dimension_mem k z
    intro i hi hm
    obtain ⟨n,hn⟩ := powers i hi hm
    rw [hn]
    match n with
    | 0 => exact ⟨1,0,by simp,by decide⟩
    | 1 => exact False.elim (missing ⟨i, hi, hm, by simpa using hn⟩)
    | n + 2 =>
      obtain ⟨a,b,eq,_,le⟩ := power_bound n
      exact ⟨a,b,eq,by omega⟩
  have eq : fusionFPDim k z.rep ^ 2 - 1 = 1 + 3 * φ := by
    rw [hz, Real.goldenRatio_sq]
    linear_combination Real.goldenRatio_sq
  rw [eq] at h
  have := region_bound (u := 2) (v := -1) (a := 1) (b := 3) (by norm_num; exact h)
  norm_num at this

end CatLib.MoritaClassification
