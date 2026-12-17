/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.LoopRestriction
public import CatLib.TwoCategory.StateSum.Pivotal.RibbonSpherical

/-! # Automatic sphericality

Quan Chen, *Pivotal and spherical structures on fusion 2-categories*,
[Hexagon 2612.01769v1](https://hexagonmath.org/pdf/2612.01769v1), §§2 and 4.

The positive evaluation is `e_X` and the negative evaluation is `e_{X#}`.
The intermediate lemmas work with `Surface.PivotalTraceData`. Theorem B
starts with the open laws in `Surface.PivotalData`. Douglas–Reutter,
Proposition 2.2.9, gives the source and target cuts in (1), and involutivity
gives the opposite tensor and adjoint comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.Chen
open CategoryTheory TwoCategory TwoCategory.StateSum TwoCategory.Gray

variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : MonoidStructure B}
  {S : Surface G} (t : S.PivotalTraceData) (p : S.PivotalData)
  (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)]

section
variable [LocallyFiniteSemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G)

include p in
/-- Equation (1). In each orientation the closed trace can be computed
at the target using the right trace or at the source using the left trace. -/
theorem equation_1 {X Y : B} {u : X ⟶ Y} (α : u ⟶ u) :
    scalar k G.unit (S.backCap α) = S.Bval k lin Y ((S.planar.dual u).right α) ∧
    S.Bval k lin Y ((S.planar.dual u).right α) = S.Bval k lin X ((S.planar.dual u).left α) ∧
    scalar k G.unit (S.frontCap α) = S.F k lin Y ((S.planar.dual u).right α) ∧
    S.F k lin Y ((S.planar.dual u).right α) = S.F k lin X ((S.planar.dual u).left α) := by
  have c := p.traceData.circular
  refine ⟨?_, (c.back_cut k lin α).symm, ?_, (c.front_cut k lin α).symm⟩
  · rw [← c.back_eq, c.back_right α]
    rfl
  · rw [← c.front_eq, c.front_right α]
    rfl

variable (X : B) [SimpleObject X]

include t in
/-- Lemma 2.1. Both spheres are nonzero, and the pivotal structure on
the category of loops at a simple object is spherical on all traces. -/
theorem lemma_2_1 :
    letI := S.planar.hasAdjoints
    letI := endRigid X
    S.Bval k lin X (𝟙 _) ≠ 0 ∧ S.F k lin X (𝟙 _) ≠ 0 ∧
      (S.compatible.loopPivotal X).IsTraceSpherical := by
  let := S.planar.hasAdjoints
  let := endRigid X
  exact ⟨t.circular.Bval_ne_zero k lin t.folds X, S.F_ne_zero k lin X,
    t.circular.loop_spherical k lin X⟩

include t in
/-- Invariance of `r_X` along nonzero 1-morphisms between simple objects. -/
theorem ratio_linked (Y : B) [SimpleObject Y] (h : Linked X Y) :
    S.ratio k lin X = S.ratio k lin Y :=
  t.circular.ratio_linked k lin h

omit [SimpleObject G.unit] in
include t lin in
/-- Lemma 4.1. Both left-loop insertions on the folds act by the same
nonzero scalar. -/
theorem lemma_4_1 :
    ∃ a : k, a ≠ 0 ∧ S.planar.HasLoopScalar (S.positive X).ev a ∧
      S.planar.HasLoopScalar (S.negative X).ev a :=
  t.folds.loopScalar k lin X

include t in
/-- Proposition 4.2. The ratio is the quotient of the dimensions of
`e_X* ≫ e_X` and `e_{X#}* ≫ e_{X#}`, both totally positive. -/
theorem proposition_4_2 [CharZero k] :
    IsTotallyPositiveAlgebraic (S.foldDim k (S.positive X).ev) ∧
    IsTotallyPositiveAlgebraic (S.foldDim k (S.negative X).ev) ∧
    S.ratio k lin X = S.foldDim k (S.positive X).ev / S.foldDim k (S.negative X).ev := by
  obtain ⟨p,q⟩ := t.circular.fold_positive k lin t.folds X
  exact ⟨p.1,q.1,(t.circular.ratio_formula k lin t.folds X).2.2⟩

include t in
/-- Lemma 4.3. The product formula holds for every coupon on the
identity of the product, including a decomposable product. -/
theorem lemma_4_3 (Y : B) [SimpleObject Y] (z : 𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y)) :
    S.Bval k lin _ z = (S.ratio k lin X * S.ratio k lin Y) * S.F k lin _ z :=
  t.nested.product t.circular k lin z

include t in
/-- Each simple summand `Z` of the tensor product realizes `r_X * r_Y`.
Any nonzero arrow from `Z` suffices. -/
theorem ratio_tensor (Y Z : B) [SimpleObject Y] [SimpleObject Z]
    {j : Z ⟶ G.obj X Y} (hj : ¬ Limits.IsZero j) :
    S.ratio k lin Z = S.ratio k lin X * S.ratio k lin Y :=
  t.nested.ratio_tensor t.circular k lin hj

end

variable [CharZero k]
include p

/-- Theorem B. Every pivotal prefusion 2-category is spherical.
The hypotheses are on open diagrams, before closing any coupon. -/
theorem theorem_B (h : IsPrefusion k G) : S.Spherical :=
  h.spherical_of_pivotal p

/-- Theorem B on an arbitrary strand, in the target-cap notation of (1). -/
theorem theorem_B_trace (h : IsPrefusion k G) {X Y : B} {u : X ⟶ Y} (α : u ⟶ u) :
    S.backCap α = S.frontCap α :=
  Surface.FourClosures.backCap_eq_frontCap (h.fourClosures_of_pivotal p) α

/-- The scalar equality in Theorem B under the identification `End(𝟙 I) ≃ₗ[k] k`. -/
theorem theorem_B_scalar (h : IsPrefusion k G) {X Y : B} {u : X ⟶ Y} (α : u ⟶ u) :
    letI := h.finite.toLocallyFiniteSemisimple
    letI := h.simple
    scalar k G.unit (S.backCap α) = scalar k G.unit (S.frontCap α) := by
  let := h.finite.toLocallyFiniteSemisimple
  let := h.simple
  exact congrArg (scalar k G.unit) (theorem_B_trace p k h α)

end CatLib.Chen
