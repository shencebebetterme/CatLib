/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:52:27 +08:00
-/
module

public import CatLib.CategoryTheory.TriangleCoproduct
public import CatLib.TensorCategory.Equivariantization.Shift
public import CatLib.TensorCategory.Equivariantization.OrbitCoproduct
public import Mathlib.CategoryTheory.Triangulated.Functor

/-! # Induced triangles for a coherent group action

For an action by triangle functors, induction sends a distinguished
triangle to a triangle of equivariant objects whose underlying triangle
is distinguished. Each vertex is a finite coproduct of translates.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.OrbitCoproduct

open CategoryTheory Category Limits Pretriangulated CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

attribute [local instance] EquivariantObject.hasShift forgetCommShift

variable (G : Type*) [Group G] {C : Type*} [Category* C] [CategoricalGroupAction G C]

section
variable [HasCoproductsOfShape G C]

/-- The unit of the orbit adjunction is the inclusion of the identity
translate, composed with the inverse unitor. -/
theorem adjunction_unit (X : C) : (adjunction G C).unit.app X = unit G X := by
  change unit G X ≫ 𝟙 _ = _
  rw [comp_id]

/-- On every summand the map induced by `f` is the corresponding
translate `T j f`. -/
@[reassoc]
theorem inclusion_map {X Y : C} (f : X ⟶ Y) (j : G) :
    Sigma.ι (family G X) j ≫ ((induction G C).map f).hom =
      (act C j).map f ≫ Sigma.ι (family G Y) j := by
  have h : f ≫ unit G Y = unit G X ≫ ((induction G C).map f).hom := by
    rw [← adjunction_unit, ← adjunction_unit]
    exact (adjunction G C).unit.naturality f
  rw [← unit_shift X j, ← unit_shift Y j, assoc]
  erw [((induction G C).map f).comm]
  rw [← Functor.map_comp_assoc, ← h, Functor.map_comp, assoc]
  rfl

end

variable [HasShift C ℤ] [∀ g : G, (act C g).CommShift ℤ]
  [∀ g h : G, NatTrans.CommShift (mulIso C g h).hom ℤ]

section
variable [HasCoproductsOfShape G C]

/-- Induce the first two arrows and extend the last arrow into the
shifted free object from its identity component. -/
def triangle (T : Triangle C) : Triangle (EquivariantObject G C) :=
  Triangle.mk ((induction G C).map T.mor₁) ((induction G C).map T.mor₂)
    ((homEquiv T.obj₃ (((induction G C).obj T.obj₁)⟦(1 : ℤ)⟧)).symm
      (T.mor₃ ≫ (unit G T.obj₁)⟦(1 : ℤ)⟧'))

/-- A translate of the given triangle maps to the underlying induced
triangle by the three coproduct inclusions. -/
def inclusion (T : Triangle C) (j : G) :
    (act C j).mapTriangle.obj T ⟶ (forget G C).mapTriangle.obj (triangle G T) where
  hom₁ := Sigma.ι (family G T.obj₁) j
  hom₂ := Sigma.ι (family G T.obj₂) j
  hom₃ := Sigma.ι (family G T.obj₃) j
  comm₁ := (inclusion_map G T.mor₁ j).symm
  comm₂ := (inclusion_map G T.mor₂ j).symm
  comm₃ := by
    change ((act C j).map T.mor₃ ≫ ((act C j).commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
      (Sigma.ι (family G T.obj₁) j)⟦(1 : ℤ)⟧' =
        Sigma.ι (family G T.obj₃) j ≫ Sigma.desc (f := family G T.obj₃)
          (fun k => (act C k).map (T.mor₃ ≫ (unit G T.obj₁)⟦(1 : ℤ)⟧') ≫
            ((act C k).commShiftIso (1 : ℤ)).hom.app _ ≫
            (shift T.obj₁ k).hom⟦(1 : ℤ)⟧') ≫ 𝟙 _
    rw [comp_id, Sigma.ι_comp_desc, Functor.map_comp, assoc, assoc,
      CategoryTheory.Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp, unit_shift]

end

variable [Finite G] [Preadditive C] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ g : G, (act C g).IsTriangulated]

/-- After forgetting equivariance, the induced triangle is the finite
sum of the distinguished translates of `T`. -/
theorem forget_triangle_distinguished (T : Triangle C) (hT : T ∈ distTriang C) :
    (forget G C).mapTriangle.obj (triangle G T) ∈ distTriang C :=
  distinguished_of_coproduct (S := fun j : G => (act C j).mapTriangle.obj T)
    (inclusion G T) (coproductIsCoproduct (family G T.obj₁))
    (coproductIsCoproduct (family G T.obj₂)) (coproductIsCoproduct (family G T.obj₃))
    (fun j => (act C j).map_distinguished T hT)

end CatLib.EquivariantObject.OrbitCoproduct
