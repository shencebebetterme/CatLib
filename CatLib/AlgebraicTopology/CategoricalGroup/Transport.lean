/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:16:00 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Diagram
public import CatLib.AlgebraicTopology.CategoricalGroup.Unit
public import CatLib.CategoryTheory.Monoidal.Prism

@[expose] public section

/-!
# A prism in a coherent diagram

A natural transformation whose components have trivialized labels
compares the two restrictions multiplicatively. Only the three
tetrahedra of each prism are needed here.
-/

noncomputable section

namespace CatLib.CategoricalGroup.Pentagon.Diagram
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe v u w b c t r
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A] {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S} {J : Type t} [Category.{r} J] (x : D.Diagram J)

/-- An identity arrow is labelled by an object isomorphic to the unit. -/
def identityIso (i : J) : x.obj (𝟙 i) ≅ 𝟙_ C :=
  (x.simplex (ComposableArrows.mk₀ i)).toFrame.unitIso 0

variable {I : Type*} [Category* I] {F H : I ⥤ J} (τ : F ⟶ H)
  (v : ∀ i, x.obj (τ.app i) ≅ 𝟙_ C)

/-- Compare the horizontal edges by joining both to the diagonal. -/
def transport {i j : I} (f : i ⟶ j) : x.obj (F.map f) ⟶ x.obj (H.map f) :=
  have := S.group.groupoid
  prismEdge (v i).inv (v j).inv (S.hom (x.comp (rfl : F.map f ≫ τ.app j = _)))
    (S.hom (x.comp (τ.naturality f).symm))

theorem transport_comp {i j l : I} {f : i ⟶ j} {g : j ⟶ l} {h : i ⟶ l}
    (p : f ≫ g = h) :
    S.hom ((x.comap F).comp p) ≫ x.transport τ v h =
      (x.transport τ v f ⊗ₘ x.transport τ v g) ≫ S.hom ((x.comap H).comp p) := by
  have := S.group.groupoid
  have a := (F.map_comp _ _).symm.trans (congrArg F.map p)
  have b := (H.map_comp _ _).symm.trans (congrArg H.map p)
  have d : F.map f ≫ F.map g ≫ τ.app l = F.map h ≫ τ.app l := by
    rw [← Category.assoc, a]
  have e : (F.map f ≫ τ.app j) ≫ H.map g = F.map h ≫ τ.app l := by
    rw [Category.assoc, ← τ.naturality g, d]
  refine prismEdge_tensor (v i).inv (v j).inv (v l).inv
    (S.hom (x.comp a)) (S.hom (x.comp b)) _ _ _ _ _ _
    (S.hom (x.comp d)) (S.hom (x.comp e)) ?_ ?_ ?_
  · exact (S.square _ _ _ _).1 ⟨x.assoc a rfl rfl d⟩
  · exact (S.square _ _ _ _).1 ⟨x.assoc rfl (τ.naturality g).symm e d⟩
  · exact (S.square _ _ _ _).1
      ⟨x.assoc (τ.naturality f).symm b e (τ.naturality h).symm⟩

end CatLib.CategoricalGroup.Pentagon.Diagram
