/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:12:23 +08:00
-/
module

public import CatLib.TwoCategory.Components
public import CatLib.FusionCategory.Center.IntrinsicDimensionSquare
public import CatLib.FusionCategory.Dimension.Intrinsic

/-! # Intrinsic dimension of simple loops

For a simple object `X`, the category `X ⟶ X` is fusion under horizontal
composition. Its intrinsic global dimension sums the squared norms of
all simple loops. No pivotal structure is required.

See Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, §1.2, in particular Proposition 1.2.27.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- Reciprocation preserves algebraicity and positivity under every
complex embedding of the algebraic part of the field. -/
theorem IsTotallyPositiveAlgebraic.inv {k : Type*} [Field k] [CharZero k] {x : k}
    (h : IsTotallyPositiveAlgebraic x) : IsTotallyPositiveAlgebraic x⁻¹ := by
  obtain ⟨m, p⟩ := h
  refine ⟨(algebraicClosure ℚ k).inv_mem m, fun σ => ?_⟩
  obtain ⟨t, ht, e⟩ := p σ
  refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
  change σ (⟨x, m⟩ : algebraicClosure ℚ k)⁻¹ = _
  rw [map_inv₀, e, Complex.ofReal_inv]

namespace FusionCategory
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category.{v} C] [FusionCategory k C]
    {D : Type*} [Category* D] [FusionCategory k D]

/-- Invariance under categorical Morita equivalence, using the intrinsic
center square and total positivity to distinguish the two square roots. -/
theorem intrinsicDim_morita [CharZero k] (h : AreCategoricallyMoritaEquivalent.{u,v} k C D) :
    intrinsicDim k C = intrinsicDim k D := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  exact h.categoricalDim (simpleDoubleDualIso k) (simpleDoubleDualIso k)

end FusionCategory

namespace TwoCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B] (X : B) [SimpleObject X]

/-- The categorical global dimension of the fusion category `X ⟶ X`. -/
def loopDim : k :=
  letI := endFusion k X
  FusionCategory.intrinsicDim k (X ⟶ X)

variable [CharZero k]

theorem loopDim_totallyPositive : IsTotallyPositiveAlgebraic (loopDim k X) := by
  let := endFusion k X
  exact FusionCategory.intrinsicDim_totallyPositive k (X ⟶ X)

theorem loopDim_ne_zero : loopDim k X ≠ 0 :=
  (loopDim_totallyPositive k X).ne_zero

theorem loopDim_eq_one_iff :
    loopDim k X = 1 ↔ Subsingleton (SimpleClass (X ⟶ X)) := by
  let := endFusion k X
  exact FusionCategory.intrinsicDim_eq_one_iff k (X ⟶ X)

end TwoCategory
end CatLib
