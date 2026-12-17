/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:24:14 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.TriangleScale
public import CatLib.TwoCategory.StateSum.TenJ.Duality
public import CatLib.TwoCategory.TwoVect.Sums

/-! # Transport of opposite coupons along equivalences of their endpoints

The change of variables for a shared tetrahedron in Douglas–Reutter
Lemma 4.1.5 consists of whiskering on both sides, followed by two
changes of the boundary strands by isomorphisms. Only the whiskerings
contribute to the rescaling of the pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {X Y U V : B} (a : Bicategory.Equivalence X Y) (b : Bicategory.Equivalence U V)

/-- Tensor two changes of edge representative with the tensor pseudofunctor. -/
def tensorEdges (G : MonoidStructure B) : Bicategory.Equivalence (G.obj X U) (G.obj Y V) :=
  mapEquivalence G.tensor (Bicategory.Equivalence.mkOfAdjointifyCounit
    (a := (X,U)) (b := (Y,V)) (f := (a.hom,b.hom)) (g := (a.inv,b.inv))
    (a.unit.prod b.unit) (a.counit.prod b.counit))

/-- Change the common input by `a` and the output by `b⁻¹`. -/
abbrev conjugateEdges : (Y ⟶ V) ⥤ (X ⟶ U) :=
  postcomp Y b.inv ⋙ precomp U a.hom

variable (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
    {f g : Y ⟶ V} {f' g' : X ⟶ U} (i : f' ≅ a.hom ≫ f ≫ b.inv) (j : g' ≅ a.hom ≫ g ≫ b.inv)

/-- The induced change of variables in an associator space. -/
def edgeHom : (f ⟶ g) ≃ₗ[k] (f' ⟶ g') := by
  let F := conjugateEdges a b
  let : F.IsEquivalence := ((postcompEquivalence (reverse b) Y).trans
    (precompInvEquivalence (reverse a) U)).isEquivalence_functor
  exact (LinearEquiv.ofBijective (F.mapLinearMap k (X := f) (Y := g))
    ⟨F.map_injective, F.map_surjective⟩).trans (Linear.homCongr k i.symm j.symm)

variable [IsAlgClosed k] [SimpleObject G.unit] [SimpleObject V]
    {S : Surface G} (c : S.Circular) (lin : TensorLinear k G)
include c in
/-- Rescaling the trace pairing by the product of the incoming scalar
and the planar dimension of the outgoing edge equivalence. -/
theorem edgeHom_pair (r : k) (h : S.planar.transfer a.hom (𝟙 _) = r • 𝟙 (𝟙 Y))
    (u : f ⟶ g) (v : g ⟶ f) :
    (S.trace k lin X U).contraction f' g' (edgeHom a b k j i v) (edgeHom a b k i j u) =
      r * S.planar.rightDim k b.hom * (S.trace k lin Y V).contraction f g v u := by
  let F := conjugateEdges a b
  change (S.trace k lin X U).contraction f' g'
    (Linear.homCongr k j.symm i.symm (F.map v)) (Linear.homCongr k i.symm j.symm (F.map u)) = _
  rw [CyclicTrace.contraction_congr, CyclicTrace.contraction_apply,
    CyclicTrace.contraction_apply, ← F.map_comp]
  exact (c.trace_whiskerLeft_scalar k lin a.hom r h ((u ≫ v) ▷ b.inv)).trans
    (by rw [c.trace_whiskerRight_inv k lin b, ← mul_assoc])

end CatLib.TwoCategory.StateSum
