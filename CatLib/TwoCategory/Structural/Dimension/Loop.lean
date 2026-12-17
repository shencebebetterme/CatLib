/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:12:23 +08:00
-/
module

public import CatLib.TwoCategory.Components
public import CatLib.FusionCategory.Center.IntrinsicDimensionSquare
public import CatLib.FusionCategory.Dimension.CategoricalImage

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
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category.{v} C] [FusionCategory k C]

/-- The intrinsic dimension `∑ i, |i|²` evaluated using any chosen
double-dual comparisons for simple representatives. -/
def intrinsicDim : k := by
  letI := SimpleClass.fintype k C
  exact categoricalDimOfIso k (simpleDoubleDualIso (C := C) k)

theorem intrinsicDim_eq (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    intrinsicDim k C = categoricalDimOfIso k s := by
  let := SimpleClass.fintype k C
  exact categoricalDimOfIso_independent k _ s

theorem intrinsicDim_eq_one_of_subsingleton (h : Subsingleton (SimpleClass C)) :
    intrinsicDim k C = 1 := by
  let := SimpleClass.fintype k C
  exact categoricalDimOfIso_eq_one_of_globalFPDim_eq_one k
    ((fusionGlobalFPDim_eq_one_iff_unitClass k).mpr (fun _ => h.elim _ _))
    (simpleDoubleDualIso (C := C) k)

theorem intrinsicDim_totallyPositive [CharZero k] :
    IsTotallyPositiveAlgebraic (intrinsicDim k C) := by
  let := SimpleClass.fintype k C
  exact categoricalDimOfIso_totallyPositive k (simpleDoubleDualIso (C := C) k)

/-- The dimension is at least one in every complex embedding of the
algebraic part of `k`. A nontrivial fusion category gives strict inequality. -/
theorem intrinsicDim_sub_one [CharZero k] :
    ∃ m : intrinsicDim k C - 1 ∈ algebraicClosure ℚ k,
      ∀ σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ,
        ∃ t : ℝ, 0 ≤ t ∧ (Nontrivial (SimpleClass C) → 0 < t) ∧
          σ ⟨intrinsicDim k C - 1, m⟩ = (t : ℂ) := by
  let := SimpleClass.fintype k C
  exact categoricalDimOfIso_sub_one_totallyNonnegative k (simpleDoubleDualIso (C := C) k)

theorem intrinsicDim_eq_one_iff [CharZero k] :
    intrinsicDim k C = 1 ↔ Subsingleton (SimpleClass C) := by
  refine ⟨fun h => ?_, intrinsicDim_eq_one_of_subsingleton k C⟩
  by_contra! e
  obtain ⟨m,p⟩ := intrinsicDim_sub_one k C
  let σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨r, _, hr, eq⟩ := p σ
  rw [show (⟨_,m⟩ : algebraicClosure ℚ k) = 0 from Subtype.ext (sub_eq_zero.mpr h),
    map_zero] at eq
  exact (Complex.ofReal_ne_zero.mpr (hr e).ne') eq.symm

variable {k C} {D : Type*} [Category* D] [FusionCategory k D]

/-- Invariance under linear monoidal equivalence. -/
theorem intrinsicDim_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k] :
    intrinsicDim k C = intrinsicDim k D := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  exact categoricalDimOfIso_equivalence k (simpleDoubleDualIso k) (simpleDoubleDualIso k) e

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
