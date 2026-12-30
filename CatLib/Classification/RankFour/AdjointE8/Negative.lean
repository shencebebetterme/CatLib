/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:00:53 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Gauge

/-! # The remaining common-coordinate sign is a change of trivalent gauge -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open Limits TensorRightComparison
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}


namespace Splitting
open Diagram
variable (S : Splitting A Y) {M N : Coefficients} {y : ℂ}

set_option maxHeartbeats 1800000

/-- Negating only the single-Y inclusion changes exactly four entries. -/
theorem negate (H : S.diagram.Recouples M) :
    (S.rescale (-1) 1).diagram.Recouples M.negated := by
  refine ⟨S.rescale_central (-1) 1 H.toCentral,⟨H.toGolden.unit,H.move,H.stay⟩,?_⟩
  obtain ⟨u,h,b₀,b₁,b₂,c₀,c₁,c₂⟩ := H.triple
  constructor
  all_goals
    simp only [Coefficients.negated,L₀,L₁,L₂,K₀,K₁,K₂,cross,rescale_single,rescale_mixed,
      rescale_vacuum,rescale_cup,rescale_fork,rescale_pass,Functor.whiskerLeft_smul,
      Functor.whiskerRight_smul,Linear.smul_comp,Linear.comp_smul]
    simp only [Units.val_neg,Units.val_one,neg_smul,smul_neg,one_smul,neg_neg]
  · rw [u]
  · exact h
  · exact b₀
  · exact b₁
  · exact b₂
  · rw [c₀]; unfold K₀ K₁ K₂; abel
  · unfold cross at c₁
    rw [c₁]; unfold K₀ K₁ K₂; abel
  · exact c₂

/-- Once the phase and the dimension are fixed, adjust one sign to make the
entire set of recoupling matrices agree. -/
theorem match_coefficients [Simple A] [Simple Y] [Simple (A ⊗ Y)] (H : S.diagram.Recouples M)
    (h : M.Reduced y) (g : N.Reduced y) (phase : M.z = N.z) :
    ∃ T : Splitting A Y, T.diagram.Recouples N := by
  rcases h.choice g phase with eq | eq
  · exact ⟨S,(h.unique g phase eq) ▸ H⟩
  · have R := S.negate H
    have hn : M.negated.Reduced y := by
      exact ⟨(S.rescale (-1) 1).equations R,⟨h.golden,h.crossing,h.product,h.square_loop⟩,
        h.first,h.second⟩
    exact ⟨_,(hn.unique g phase (show -M.c02 = N.c02 by rw [eq,neg_neg])) ▸ R⟩

end Splitting

end CatLib.RankFour.AdjointE8
