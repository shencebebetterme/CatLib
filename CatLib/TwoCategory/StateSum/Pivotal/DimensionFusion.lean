/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:05:47 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Dimension
public import CatLib.TwoCategory.StateSum.Pivotal.SphereProduct
import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Dimension from fusion channels

Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, Corollary B.5. Bending the **first** input gives the
same sum of squares already for the front trace. We compare the two
sums in a common hom category out of the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray TenJ
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  (S : Surface G)
  (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

/-- Sum of squares of planar dimensions of strands from the tensor unit. -/
def vacuumSquares (X : B) : k :=
  let := LocallyFiniteSemisimple.finite (k := k) G.unit X
  let := SimpleClass.fintype k (G.unit ⟶ X)
  ∑ i : SimpleClass (G.unit ⟶ X), (S.planar.trace k G.unit X).tr i.rep (𝟙 _) ^ 2

/-- Bending identifies the simple channels and their trace values. -/
theorem dim_sq_bend (X A : B) [Fintype (SimpleClass (X ⟶ A))] :
    ∑ i : SimpleClass (X ⟶ A), S.dim k lin i.rep ^ 2 =
      S.vacuumSquares k (G.obj (S.dual X) A) := by
  let F := bend (S.positive X) A
  let : F.IsEquivalence := bend_isEquivalence k lin _ _
  let T := S.planar.trace k G.unit (G.obj (S.dual X) A)
  let := LocallyFiniteSemisimple.finite (k := k) G.unit (G.obj (S.dual X) A)
  let := SimpleClass.fintype k (G.unit ⟶ G.obj (S.dual X) A)
  unfold vacuumSquares
  refine Fintype.sum_equiv (SimpleClass.equivOfEquivalence F.asEquivalence) _ _ fun i => ?_
  change T.tr (F.obj i.rep) (F.map (𝟙 i.rep)) ^ 2 =
    T.tr (SimpleClass.mapEquivalence F i).rep (𝟙 _) ^ 2
  rw [F.map_id]
  have e := SimpleClass.mapRepIso F i
  exact congrArg (· ^ 2) (by
    simpa only [Iso.hom_inv_id, Iso.inv_hom_id] using T.cyclic e.inv e.hom)

variable {S} (n : S.Nested) (hs : S.Spherical) (c : S.Circular)

include n in
/-- Frobenius reciprocity for the sum over simple fusion channels. -/
theorem Nested.dim_sq_fusion (X Y A : B)
    [Fintype (SimpleClass (G.obj X Y ⟶ A))]
    [Fintype (SimpleClass (Y ⟶ G.obj (S.dual X) A))] :
    ∑ i : SimpleClass (G.obj X Y ⟶ A), S.dim k lin i.rep ^ 2 =
    ∑ j : SimpleClass (Y ⟶ G.obj (S.dual X) A), S.dim k lin j.rep ^ 2 := by
  rw [S.dim_sq_bend, S.dim_sq_bend, n.dual_tensor]
  exact congrArg (S.vacuumSquares k) (G.assoc_obj _ _ _)

include hs in
theorem dim_eq_back (X : B) : S.dim k lin (𝟙 X) = S.Bval k lin X (𝟙 _) :=
  S.trace_back k lin hs (𝟙 (𝟙 X))

include n hs c in
/-- Multiplicativity in the front convention. -/
theorem Nested.dim_tensor (X Y : B) :
    S.dim k lin (𝟙 (G.obj X Y)) = S.dim k lin (𝟙 X) * S.dim k lin (𝟙 Y) := by
  simp only [dim_eq_back k lin hs, n.Bval_tensor c k lin]

/-- Object dual involutivity (Douglas–Reutter, Definition 2.2.4 C7)
with the evaluation comparison. In the paper the negative pair at
`X` is obtained from the positive pair at `X#`. Here a `Surface` allows
independent choices, so we identify the two evaluations up to a
2-isomorphism after transporting along C7. -/
structure InvolutiveFolds (S : Surface G) where
  twice (X : B) : S.dual (S.dual X) = X
  evaluation (X : B) : (S.negative (S.dual X)).ev ≅
    eqToHom (congrArg (fun Z => G.obj Z (S.dual X)) (twice X)) ≫ (S.positive X).ev

include c hs in
/-- Reversing the region orientation does not change its dimension. -/
theorem InvolutiveFolds.dim_dual (d : S.InvolutiveFolds) (X : B) :
    S.dim k lin (𝟙 (S.dual X)) = S.dim k lin (𝟙 X) := by
  rw [dim_eq_back k lin hs X, c.Bval_id]
  change S.F k lin (S.dual X) (𝟙 _) = _
  rw [c.F_id, S.planar.rightDim_iso k (d.evaluation X)]
  suffices h : ∀ {U V : B} (p : U = V) (f : V ⟶ G.unit),
      S.planar.rightDim k (eqToHom p ≫ f) = S.planar.rightDim k f from h _ _
  intro U V p f
  subst U
  exact S.planar.rightDim_iso k (λ_ f)

end CatLib.TwoCategory.StateSum.Surface

namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray TenJ
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {S : Surface G} (n : S.Nested) (c : S.Circular)
  (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [FinitePresemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G)
  [Fintype (Edge B)]

include n c

/-- Summing the second input and its channels leaves the sphere of
the bent region. No sphericality or dual involutivity is used here. -/
theorem Nested.fusion_row (X A : B)
    [∀ y : Edge B, Fintype (SimpleClass (G.obj X y.obj ⟶ A))] :
    ∑ y : Edge B, (∑ i : SimpleClass (G.obj X y.obj ⟶ A),
      S.dim k lin i.rep ^ 2) * y.weight k S lin = S.dim k lin (𝟙 (G.obj (S.dual X) A)) := by
  let := LocallyFiniteSemisimple.finite (k := k) (B := B)
  let : ∀ y : Edge B, Fintype (SimpleClass (y.obj ⟶ G.obj (S.dual X) A)) :=
    fun y => SimpleClass.fintype k (y.obj ⟶ G.obj (S.dual X) A)
  rw [← c.incoming k lin]
  exact Finset.sum_congr rfl fun y _ => by rw [n.dim_sq_fusion k lin]

/-- Douglas–Reutter B.5 before division by the sphere value.
The output `A` can be decomposable and can have zero dimension. -/
theorem InvolutiveFolds.fusion_total (d : S.InvolutiveFolds) (hs : S.Spherical) (A : B)
    [∀ x y : Edge B, Fintype (SimpleClass (G.obj x.obj y.obj ⟶ A))] :
    ∑ x : Edge B, (∑ y : Edge B, (∑ i : SimpleClass (G.obj x.obj y.obj ⟶ A),
      S.dim k lin i.rep ^ 2) * y.weight k S lin) * x.weight k S lin =
        dimension k B * S.dim k lin (𝟙 A) := by
  rw [← Edge.weighted_spheres k S lin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [n.fusion_row c k lin, n.dim_tensor k lin hs c, d.dim_dual k lin hs c]
  exact mul_right_comm _ _ _

/-- Douglas–Reutter, Corollary B.5. Fusion channels with a fixed
simple output recover the intrinsic dimension of the 2-category. -/
theorem InvolutiveFolds.fusion (d : S.InvolutiveFolds) (hs : S.Spherical) (A : B)
    [SimpleObject A] [∀ x y : Edge B, Fintype (SimpleClass (G.obj x.obj y.obj ⟶ A))] :
    (∑ x : Edge B, (∑ y : Edge B, (∑ i : SimpleClass (G.obj x.obj y.obj ⟶ A),
      S.dim k lin i.rep ^ 2) * y.weight k S lin) * x.weight k S lin) /
        S.dim k lin (𝟙 A) = dimension k B := by
  exact (div_eq_iff (S.F_ne_zero k lin A)).mpr (d.fusion_total n c k lin hs A)

end CatLib.TwoCategory.StateSum.Surface
