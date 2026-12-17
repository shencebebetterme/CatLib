/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:21:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumBasis

/-! # Uniform bounds on sums of words

Composition and the trace use the ultrametric inequality. The
opposite test needs only one maximizing block.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C] {X Y Z U : C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame
variable (x : SumFrame L X) (y : SumFrame L Y) (z : SumFrame L Z) (u : SumFrame L U)
    (h : WordLattice p δ ar w a) (hw : IsNonarchimedean w)

theorem entry_le (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) (f : X ⟶ Y) (i j) :
    a.sizes w (x.label i) (y.label j) (x.entry y f i j) ≤ norm x y a w f :=
  (norm_le_iff x y a f _).mp le_rfl i j

theorem zero (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) :
    norm x y a w 0 = 0 := by simp [norm,basisSize]

theorem pos (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) (f : X ⟶ Y) (hf : f ≠ 0) :
    0 < norm x y a w f := basisSize.pos w _ _ hf

theorem scalar (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) (c : k) (f : X ⟶ Y) :
    norm x y a w (c • f) = w c * norm x y a w f := basisSize.smul w _ c f

include hw in
theorem add (a : Lattice k L d) (f g : X ⟶ Y) :
    norm x y a w (f + g) ≤ max (norm x y a w f) (norm x y a w g) :=
  CoordinateExtension.norm_add w hw _ (basis x y a) (fun _ => rfl) f g

include h in
theorem identity : norm x x a w (𝟙 X) ≤ 1 := by
  rw [norm_le_iff]
  intro i j
  rw [BlockFrame.entry,Category.id_comp]
  by_cases he : i = j
  · subst j
    rw [x.diag]
    exact h.id _
  · rw [x.off i j he]
    simp [Lattice.sizes,basisSize]

include h hw in
theorem comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    norm x z a w (f ≫ g) ≤ norm x y a w f * norm y z a w g := by
  rw [norm_le_iff]
  intro i l
  rw [BlockFrame.entry_comp _ y]
  refine CoordinateExtension.norm_sum_le w hw _ (a (x.label i) (z.label l)) (fun _ => rfl) _ _ _ fun j => ?_
  exact (h.comp _ _ _ _ _).trans (mul_le_mul' (entry_le x y a w f i j) (entry_le y z a w g j l))

include hw in
theorem scalar_sum {T : Type} [Fintype T] (f : T → k) (r : ℝ≥0) (h : ∀ i, w (f i) ≤ r) :
    w (∑ i, f i) ≤ r := by
  rcases isEmpty_or_nonempty T with he|he
  · simp
  exact (hw.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun i _ => h i)

include h hw in
theorem trace (f : X ⟶ Y) (g : Y ⟶ X) :
    w (comparisonTrace k p.iso X (f ≫ g)) ≤ norm x y a w f * norm y x a w g := by
  rw [BlockFrame.trace_comp x y]
  refine scalar_sum hw _ _ fun i => scalar_sum hw _ _ fun j => ?_
  exact (h.trace _ _ _ _).trans (mul_le_mul' (entry_le x y a w f i j) (entry_le y x a w g j i))

end SumFrame
end CatLib.Frobenius.FusionTree
