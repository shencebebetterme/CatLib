/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:41:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumUnitors
public import CatLib.FusionCategory.Frobenius.MarkCoherence
public import CatLib.FusionCategory.Frobenius.PresentedNorm

/-! # The source unit uses its specified one-word presentation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {C : Type 1} [Category.{0} C] {I S : Type} {L : I → C}
    [FusionCategory ℂ C] {X Y Z : C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice ℂ L d}
    {p : PivotalStructure C} {δ : ℂ} {ar : S → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}

namespace Presentations

variable (P : Presentations ℂ L) {u : FusionTree I} (e : u.obj L ≅ 𝟙_ C)

def withUnit : Presentations ℂ L where
  frame A := if ha : A = 𝟙_ C then ha.symm ▸ SumFrame.unit e else P.frame A

theorem layout_unit : (withUnit P e).frame (𝟙_ C) = SumFrame.unit e := by
  simp [withUnit]

variable (hw : IsNonarchimedean w) (hδ : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w a) (hc : SumFrame.Associators L a w)
    (hu : SumFrame.Unitors u e a w)

include hc hu in
theorem coherent :
    SourceMark.Coherent ((withUnit P e).sourceNorm hw hδ hd h) where
  assoc A B D := by
    let Q := withUnit P e
    exact ⟨SumFrame.assoc_hom (Q.layout A) (Q.layout B) (Q.layout D) h hc,
      SumFrame.assoc_inv (Q.layout A) (Q.layout B) (Q.layout D) h hc⟩
  left A := by
    let Q := withUnit P e
    let x := Q.layout A
    let U := Q.frame (𝟙_ C)
    let Y := Q.eval.obj A
    change SumFrame.norm (SumFrame.tensor U x) x a w (λ_ Y).hom ≤ 1 ∧
      SumFrame.norm x (SumFrame.tensor U x) a w (λ_ Y).inv ≤ 1
    rw [show U = SumFrame.unit e from layout_unit P e]
    exact ⟨SumFrame.left_hom x h hu,SumFrame.left_inv x h hu⟩
  right A := by
    let Q := withUnit P e
    let x := Q.layout A
    let U := Q.frame (𝟙_ C)
    let Y := Q.eval.obj A
    change SumFrame.norm (SumFrame.tensor x U) x a w (ρ_ Y).hom ≤ 1 ∧
      SumFrame.norm x (SumFrame.tensor x U) a w (ρ_ Y).inv ≤ 1
    rw [show U = SumFrame.unit e from layout_unit P e]
    exact ⟨SumFrame.right_hom x h hu,SumFrame.right_inv x h hu⟩

end Presentations
end CatLib.Frobenius.FusionTree
