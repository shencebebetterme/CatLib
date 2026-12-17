/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:27:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TensorAxes

/-! # The mixed tensor action in the original factor order -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open PlacePermutation Reynolds
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {I : Type} {s : Finset I} {k : Type} [Field k] {d : I → ℕ}


namespace TensorAxes
variable {R S : Type} (x : TensorAxes d k s R) (y : TensorAxes d k s S)
    (f : R → S → k)

def pack : LocalTensor d k :=
  ⟨s,x.count,y.count,Matrix.of fun i j => f (x.index i) (y.index j)⟩

variable [Fintype R] [Fintype S]

def transform (g : GroupTuple d k) (i : R) (j : S) :=
  ∑ c, (∑ r, x.act g i r * f r c) * y.act g⁻¹ c j

theorem block (g : GroupTuple d k) (i : (pack x y f).Rows) (j : (pack x y f).Cols) :
    (pack x y f).block g i j = transform x y f g (x.index i) (y.index j) := by
  let : DecidableEq s := fun a b => Classical.propDecidable (a = b)
  unfold LocalTensor.block
  dsimp only [pack,blockAction]
  simp only [Matrix.mul_apply,Matrix.of_apply,transform]
  apply Fintype.sum_equiv y.index
  intro c
  rw [← y.entry]
  refine congrArg₂ (· * ·) ?_ rfl
  apply Fintype.sum_equiv x.index
  intro r
  rw [← x.entry]
  rfl

theorem integral (w : AbsoluteValue k ℝ≥0) (g : GroupTuple d k) :
    (pack x y f).Integral w g ↔ ∀ i j, w (transform x y f g i j) ≤ 1 := by
  constructor
  · intro h i j
    have hh := h (x.index.symm i) (y.index.symm j)
    rw [block,x.index.apply_symm_apply,y.index.apply_symm_apply] at hh
    exact hh
  · intro h i j
    rw [block]
    exact h _ _

end TensorAxes
end CatLib.Frobenius
