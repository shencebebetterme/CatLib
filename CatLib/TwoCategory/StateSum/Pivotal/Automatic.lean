/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:11:24 +08:00
-/
module

public import CatLib.TwoCategory.Prefusion
public import CatLib.TwoCategory.StateSum.Pivotal.FoldScalar
public import CatLib.TwoCategory.StateSum.Pivotal.Ratio
public import CatLib.TwoCategory.StateSum.Pivotal.SphereProduct

/-! # Automatic sphericality of pivotal prefusion 2-categories

Quan Chen, *Pivotal and spherical structures on fusion 2-categories*,
[Hexagon 2612.01769v1](https://hexagonmath.org/pdf/2612.01769v1), §4.

We use the separate circular trace identities of Douglas–Reutter,
Proposition 2.2.9, together with the tensor and adjoint laws for folds.
No splitting of separable monads or condensation completeness is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y : B}
    {f : X ⟶ Y}
variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

omit [Strict B] [SimpleObject G.unit] in
/-- Nesting computes the Gram dimension from the loop scalar and the
right dimension of the original strand. -/
theorem Compatible.rightDim_star_comp {P : Planar B} (c : Compatible P)
    [SimpleObject Y] {a : k} (h : P.HasLoopScalar f a) :
    P.rightDim k ((P.dual f).star ≫ f) = a * P.rightDim k f := by
  rw [Planar.rightDim, c.right_star_comp, show sourceAction _ f = _ from h]
  exact map_smul ((P.scalarRightTrace k X Y).tr f) a (𝟙 f)

namespace Surface

/-- The part of pivotality used by the sphericality theorem. The circular
identities compare two cuts of the same oriented sphere. The nested folds
and the adjunctions impose no equation between the two sphere values. -/
structure PivotalTraceData (S : Surface G) where
  circular : S.Circular
  folds : S.FoldAdjoints
  nested : S.Nested

variable {S : Surface G} (c : S.Circular) (d : S.FoldAdjoints)

include c d in
/-- Nonvanishing of the back evaluation before proving sphericality. -/
theorem Circular.Bval_ne_zero (X : B) [SimpleObject X] : S.Bval k lin X (𝟙 _) ≠ 0 := by
  let := S.simple_positive_ev k lin X (d.positive X)
  rw [c.Bval_id]
  exact S.planar.right_id_ne_zero k _

variable (S) in
/-- Dimension in the loop category of the vacuum of the object `u* ≫ u`. -/
def foldDim {A : B} (u : A ⟶ G.unit) := S.planar.rightDim k ((S.planar.dual u).star ≫ u)

include c d in
/-- Both Gram dimensions are nonzero and their quotient computes the
sphere ratio. The common factor from the two cusps cancels. -/
theorem Circular.ratio_formula (X : B) [SimpleObject X] :
    S.foldDim k (S.positive X).ev ≠ 0 ∧ S.foldDim k (S.negative X).ev ≠ 0 ∧
    S.ratio k lin X = S.foldDim k (S.positive X).ev / S.foldDim k (S.negative X).ev := by
  obtain ⟨a,na,hp,hn⟩ := d.loopScalar k lin X
  unfold foldDim ratio
  rw [S.compatible.rightDim_star_comp k hp, S.compatible.rightDim_star_comp k hn,
    ← c.Bval_id k lin, ← c.F_id k lin]
  exact ⟨mul_ne_zero na (c.Bval_ne_zero k lin d X),
    mul_ne_zero na (S.F_ne_zero k lin X), (mul_div_mul_left _ _ na).symm⟩

variable (t : S.PivotalTraceData)

include t in
/-- The sphere ratio at any simple object is a root of unity, even
before imposing characteristic zero or proving positivity. -/
theorem PivotalTraceData.ratio_isOfFinOrder (dec : HasSimpleDecompositions B)
    (fin : FiniteSimpleObjects B) (X : B) [SimpleObject X] :
    IsOfFinOrder (S.ratio k lin X) := by
  apply t.circular.ratio_isOfFinOrder k lin dec fin X
  · intro Y _ z
    exact t.nested.product t.circular k lin z
  · intro Y _
    rw [t.nested.Bval_tensor t.circular k lin]
    exact mul_ne_zero (t.circular.Bval_ne_zero k lin t.folds Y)
      (t.circular.Bval_ne_zero k lin t.folds X)

variable [CharZero k]

include c d lin in
/-- Both dimensions are totally positive algebraic integers. -/
theorem Circular.fold_positive (X : B) [SimpleObject X] :
    (IsTotallyPositiveAlgebraic (S.foldDim k (S.positive X).ev) ∧
      IsIntegral ℤ (S.foldDim k (S.positive X).ev)) ∧
    (IsTotallyPositiveAlgebraic (S.foldDim k (S.negative X).ev) ∧
      IsIntegral ℤ (S.foldDim k (S.negative X).ev)) := by
  obtain ⟨np,nn,_⟩ := c.ratio_formula k lin d X
  exact ⟨S.planar.right_gram_totallyPositive k S.compatible _ np,
    S.planar.right_gram_totallyPositive k S.compatible _ nn⟩

include c d in
theorem Circular.ratio_positive (X : B) [SimpleObject X] :
    IsTotallyPositiveAlgebraic (S.ratio k lin X) := by
  obtain ⟨⟨hp,_⟩,⟨hn,_⟩⟩ := c.fold_positive k lin d X
  rw [(c.ratio_formula k lin d X).2.2]
  exact hp.div hn

include t k lin

/-- Automatic sphericality from local finite semisimplicity, finite simple
decompositions and finitely many equivalence classes of simple objects. -/
theorem PivotalTraceData.spherical (dec : HasSimpleDecompositions B)
    (fin : FiniteSimpleObjects B) : S.Spherical := by
  apply t.circular.spherical_of_simple k lin dec
  intro X _
  exact (t.circular.ratio_positive k lin t.folds X).eq_one_of_isOfFinOrder
    (t.ratio_isOfFinOrder k lin dec fin X)

/-- All four source and target evaluations agree on every closed coupon. -/
theorem PivotalTraceData.fourClosures (dec : HasSimpleDecompositions B)
    (fin : FiniteSimpleObjects B) : S.FourClosures :=
  t.circular.fourClosures (t.spherical k lin dec fin)

end Surface
end CatLib.TwoCategory.StateSum

namespace CatLib.TwoCategory.Gray
open CategoryTheory StateSum
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : MonoidStructure B}
  {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] {S : Surface G}

/-- A pivotal prefusion 2-category is spherical. This form takes the
finiteness, linearity and unit hypotheses from a single witness. -/
theorem IsPrefusion.spherical (h : IsPrefusion k G) (t : S.PivotalTraceData) : S.Spherical := by
  let := h.finite.toLocallyFiniteSemisimple
  let := h.simple
  exact t.spherical k h.linear h.finite.decomposition h.finite.finiteSimples

/-- Both cuts in both orientations agree on every 2-endomorphism. -/
theorem IsPrefusion.fourClosures (h : IsPrefusion k G) (t : S.PivotalTraceData) :
    S.FourClosures :=
  t.circular.fourClosures (h.spherical t)

/-- Specialization to the existing Gray fusion interface. -/
theorem IsFusion.spherical (h : IsFusion k G) (t : S.PivotalTraceData) : S.Spherical :=
  h.prefusion.spherical t

end CatLib.TwoCategory.Gray
