/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:53:20 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.OrbitTriangle
public import CatLib.TensorCategory.Equivariantization.Separable
public import CatLib.CategoryTheory.TriangleProjector

/-! # Chen, Lemma 4.4(3)

A finite group acts on an idempotent complete pretriangulated category
by triangle functors. The multiplication comparisons respect the shifts.
With the resulting pointwise shift, and with invertible group order, there
is a unique pretriangulation making the forgetful functor triangulated.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject

open CategoryTheory Category Limits Pretriangulated CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

attribute [local instance] EquivariantObject.hasShift forgetCommShift

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
  [Preadditive C] [HasZeroObject C]

/-- The initial object is a zero object since the equivariant category
has additive Hom groups. -/
instance hasZeroObject [HasBinaryProducts C] : HasZeroObject (EquivariantObject G C) :=
  hasZeroObject_of_hasInitial_object

variable (G C) [Fintype G] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ g : G, (act C g).CommShift ℤ]
  [∀ g h : G, NatTrans.CommShift (mulIso C g h).hom ℤ]
  [∀ g : G, (act C g).IsTriangulated]
  (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))

include div in
/-- Every equivariant morphism is a retract of a morphism of free
objects with an induced distinguished cone. -/
theorem cone_cover {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    ∃ T : Triangle (EquivariantObject G C), (forget G C).mapTriangle.obj T ∈ distTriang C ∧
      Nonempty (RetractArrow f T.mor₁) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f.hom
  let S := Triangle.mk f.hom g h
  let adj := OrbitCoproduct.adjunction G C
  let s := forgetSeparation G C div
  let i := s.sectionOfRight adj
  refine ⟨OrbitCoproduct.triangle G S, OrbitCoproduct.forget_triangle_distinguished G S hT,
    ⟨Arrow.homMk (i.app X) (i.app Y) (i.naturality f).symm,
      Arrow.homMk (adj.counit.app X) (adj.counit.app Y) (adj.counit.naturality f).symm, ?_⟩⟩
  exact Arrow.hom_ext _ _ (NatTrans.congr_app (s.section_counit adj) X)
    (NatTrans.congr_app (s.section_counit adj) Y)

variable [IsIdempotentComplete C]

/-- The pretriangulated structure in which a triangle is distinguished
precisely if the underlying triangle is distinguished. -/
@[instance_reducible]
def pretriangulated : Pretriangulated (EquivariantObject G C) :=
  (forgetSeparation G C div).pretriangulatedOfRetracts (cone_cover G C div)

/-- With the induced pretriangulation, forgetting is a triangle functor. -/
theorem forget_isTriangulated :
    letI := pretriangulated G C div
    (forget G C).IsTriangulated := by
  let := pretriangulated G C div
  exact ⟨fun _ h => h⟩

omit [Fintype G] [∀ g : G, (act C g).IsTriangulated] [IsIdempotentComplete C] in
private theorem pretriangulated_ext (P Q : Pretriangulated (EquivariantObject G C))
    (h : P.distinguishedTriangles = Q.distinguishedTriangles) : P = Q := by
  cases P
  cases Q
  congr

include div in
/-- Chen, Lemma 4.4(3). For the pointwise shift and its identity comparison
with forgetting, there is exactly one such pretriangulated structure. -/
theorem existsUnique_pretriangulated :
    ∃! P : Pretriangulated (EquivariantObject G C),
      letI := P
      (forget G C).IsTriangulated := by
  refine ⟨pretriangulated G C div, forget_isTriangulated G C div, ?_⟩
  intro P hP
  let := P
  have : (forget G C).IsTriangulated := hP
  apply pretriangulated_ext
  exact Set.ext (fun T => ((forgetSeparation G C div).map_distinguished_iff T).symm)

end CatLib.EquivariantObject
