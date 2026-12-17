/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:25:30 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeComparison
public import CatLib.Modular.WZW.LongestLoop

/-! # Reciprocity tests for the Weyl formula

An unknown character with a known expansion in Weyl characters can be
tested against every probe whose character has already been identified.
The Hopf pairing gives linear equations on the expansion coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} {I : Type} [Fintype I]

theorem character_reciprocity (h : t.LongestAction k) (a : Weight t k)
    (f : I → Weight t k) (z : I → ℂ)
    (he : ∀ b, a.actualCharacter b =
      t.character k a.val b + ∑ i, z i * t.character k (f i).val b)
    {g : (Fin t.rank → ℕ) → ℂ} (hg : g ∈ t.probeSpace k) :
    ((a.qdim : ℂ) - h.dimension a) * g a.val +
      ∑ i, z i * (f i).qdim * g (f i).val = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨c,hc,rfl⟩ := hg
    simp_rw [t.probeValue_integrable k c, fun b => c.actualCharacter_eq b hc]
    have e := h.hopfLink_symm a c
    rw [c.actualCharacter_eq a hc, h.dimension_eq_qdim c hc, he, mul_add, mul_sum,
      ← t.qdim_character_symm k a c] at e
    simp_rw [mul_left_comm (c.qdim : ℂ) (z _), ← t.qdim_character_symm k (f _) c] at e
    rw [sub_mul, e]
    simp_rw [mul_assoc (z _)]
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    linear_combination hx + hy
  | smul r x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ r, ← mul_sum, ← mul_add, hx, mul_zero]

end CatLib.WZW.DynkinType
