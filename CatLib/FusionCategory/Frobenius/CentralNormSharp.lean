/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:16:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralNorm

/-! # The trace dual of the target norm

With multiplicative norms the infimum of valuation differences is
a supremum of quotients. The zero test contributes zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E] {q : PivotalStructure D}
    {p : PivotalStructure E} {w : AbsoluteValue k ℝ≥0}
    {F : D ⥤ E} [F.Monoidal]

local notation "T" => SourceMark.tags (dual (k := k) F)

variable {r : Sizes D}
    {s : WordNormBounds ((SourceMark.tags (dual (k := k) F)).pivot p)
      (SourceMark.tags (dual (k := k) F)).Word}

/-- The target trace-dual norm on a word Hom space, in multiplicative notation. -/
def sharp (w : AbsoluteValue k ℝ≥0) (s : WordNormBounds ((T).pivot p) (T).Word)
    {X Y : (T).Obj} (f : X ⟶ Y) : ℝ≥0 :=
  ⨆ g : Y ⟶ X, w (comparisonTrace k ((T).pivot p).iso X (f ≫ g)) / s.size g

/-- The two inequalities for the dual norm in equation (6.1), with
a single comparison factor independent of all word presentations. -/
theorem Estimates.dual_bounds (h : Estimates p w F r s) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ {X Y}, (T).Word X → (T).Word Y → ∀ f : X ⟶ Y,
      sharp w s f ≤ s.size f ∧ s.size f ≤ K * sharp w s f := by
  obtain ⟨K,hK,ht⟩ := h.test
  refine ⟨K,hK,?_⟩
  intro X Y hx hy f
  let φ (g : Y ⟶ X) := w (comparisonTrace k ((T).pivot p).iso X (f ≫ g)) / s.size g
  have hu : ∀ g, φ g ≤ s.size f := by
    intro g
    by_cases hg : g = 0
    · simp [φ,hg]
    exact (div_le_iff₀ (s.pos hy hx g hg)).mpr (h.trace hx hy f g)
  refine ⟨ciSup_le hu, ?_⟩
  by_cases hf : f = 0
  · rw [hf,s.zero hx hy]
    exact bot_le
  obtain ⟨g,hg,he⟩ := ht hx hy f hf
  have hb : BddAbove (Set.range φ) := ⟨s.size f,Set.forall_mem_range.mpr hu⟩
  refine le_trans ?_ (mul_le_mul_right (le_ciSup hb g) K)
  unfold φ
  rw [← mul_div_assoc, le_div_iff₀ hg]
  exact he

end CatLib.Frobenius.CentralNorm
