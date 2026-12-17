/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:30:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeterminantChange
public import CatLib.FusionCategory.Frobenius.FiltrationPath

/-! # Determinant defect for a pair of filtrations

Compare the restricted norm on the sum with the quotient norm from
addition. The determinant change is nonnegative and equals the defect
in the four-term inclusion-exclusion formula. This is the calculation
preceding (7.2) of Hexagon 2612.01644v2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module
open scoped NNReal Classical

variable {k : Type*} [Field k] (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    {K A B W : Type*} [AddCommGroup K] [Module k K] [Module.Finite k K]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

include hv in
/-- The reference volume elements can be chosen independently on the two
factors. The induced bases specify compatible reference elements on the
kernel and quotient. -/
theorem addition_defect (i : K →ₗ[k] A × B) (p : A × B →ₗ[k] W)
    (hi : Function.Injective i) (hex : Function.Exact i p) (hp : Function.Surjective p)
    (a : Basis ι k A) (b : Basis κ k B)
    (e : Basis (Fin (finrank k K)) k K) (c : Basis (Fin (finrank k W)) k W)
    (he : ∀ x, coordSupNorm v e x = coordSupNorm v (a.prod b) (i x))
    (hc : ∀ x, coordSupNorm v c (p x) ≤ coordSupNorm v (a.prod b) x) :
    ∃ q : Basis (Fin (finrank k W)) k W, InducedBases v i p (a.prod b) e q ∧
      0 ≤ detValue v c q ∧
      ∀ (a₀ : Basis ι k A) (b₀ : Basis κ k B)
        (e₀ : Basis (Fin (finrank k K)) k K) (c₀ : Basis (Fin (finrank k W)) k W),
        InducedBases v i p (a₀.prod b₀) e₀ c₀ →
        detValue v c c₀ + detValue v e e₀ - detValue v a a₀ - detValue v b b₀ =
          detValue v c q := by
  obtain ⟨_, q, hq⟩ := InducedBases.exists_of_exact hv hi hex hp (a.prod b)
  have h : InducedBases v i p (a.prod b) e q := ⟨he, hq.project, hq.lift⟩
  refine ⟨q, h, detValue_nonneg v hv c q ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl, hx⟩ := h.lift y
    exact (hc x).trans hx
  · intro a₀ b₀ e₀ c₀ h₀
    have eq := detValue_exact v hv hi hex h h₀
    rw [detValue_prod] at eq
    rw [detValue_trans v c q c₀]
    linarith

namespace FiltrationSquare
variable {J : Type*} [Fintype J] (t : J → FiltrationSquare) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j)

/-- Sum the multiplicity-space determinants with FP weights. -/
def weighted : FiltrationSquare where
  ambient := ∑ j, w j * (t j).ambient
  left := ∑ j, w j * (t j).left
  right := ∑ j, w j * (t j).right
  join := ∑ j, w j * (t j).join
  meet := ∑ j, w j * (t j).meet
  nonneg := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro j _
    rw [← mul_add, ← mul_sub, ← mul_sub]
    exact mul_nonneg (hw j) (t j).nonneg

theorem theta_weighted : (weighted t w hw).theta = ∑ j, w j * (t j).theta := by
  simp only [weighted, theta, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end FiltrationSquare
end CatLib.Frobenius
