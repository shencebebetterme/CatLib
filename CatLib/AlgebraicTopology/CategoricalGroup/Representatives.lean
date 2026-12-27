/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:36:42 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Classes
public import CatLib.AlgebraicTopology.Realization.ClassAlongEdge

@[expose] public section

/-! # Characterizing the class of a diagram by a homotopy

A path along an edge labelled by the unit lets us move the basepoint
in the geometric realization without changing the class.
-/

noncomputable section

namespace CatLib.CategoricalGroup.Pentagon.Diagram
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe v u w b c
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A] {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S} {J : Type} [Category.{max u b c} J]

open Convexity
open scoped Convexity.StdSimplex

variable (j : J) (p : D.nerve _⦋0⦌)
local notation "i₀" => baseVertex j

/-- The classifying equivalence from diagrams to pointed continuous maps. -/
def classification :
    Classes D j ≃ PointedHomotopyClasses (pointedRealization i₀) (pointedRealization p) :=
  (exists_classification j p).choose

theorem classification_based (φ : Based j p)
    (f : pointedRealization i₀ ⟶ pointedRealization p)
    (h : f.right = SSet.toTop.map φ.1) :
    classification j p (classOf j (ofMap φ.1)) = PointedTopCat.homotopyClass f :=
  (exists_classification j p).choose_spec φ f h

/-- A homotopy to a representative of the given based class, with
prescribed motion of the basepoint. -/
def Represents (x : D.Diagram J)
    (c : PointedHomotopyClasses (pointedRealization i₀) (pointedRealization p)) : Prop :=
  let φ : (pointedRealization i₀).right ⟶ (pointedRealization p).right :=
    SSet.toTop.map x.toMap
  ∃ (f : pointedRealization i₀ ⟶ pointedRealization p) (H : φ.hom.Homotopy f.right.hom)
      (e : D.nerve _⦋1⦌),
    PointedTopCat.homotopyClass f = c ∧
      Nonempty ((show D.Simplex (Fin 2) from e).edge 0 1 (by decide) ≅ 𝟙_ C) ∧
      ∀ t, H (t, (pointedRealization i₀).pt) = simplexMap e (StdSimplex.homeomorphI.symm t)

theorem classification_eq_iff (x : D.Diagram J)
    (c : PointedHomotopyClasses (pointedRealization i₀) (pointedRealization p)) :
    classification j p (classOf j x) = c ↔ Represents j p x c := by
  have := D.kanComplex
  refine SSet.eq_iff_exists_homotopy_along (b := i₀) (v := p)
    (T := fun φ => Related j x (ofMap φ))
    (P := fun e => Nonempty ((show D.Simplex (Fin 2) from e).edge 0 1 (by decide) ≅ 𝟙_ C))
    ?_ ?_ (φ := x.toMap) ?_ ?_ c
  · intro K h e
    exact h.trans ((related_iff_exists_homotopy_along j _ _).mpr ⟨K,rfl,rfl,e⟩)
  · intro φ f hp hf h
    rw [(classOf_eq_iff j _ _).mpr h]
    exact classification_based j p ⟨φ,hp⟩ f hf
  · rw [ofMap_toMap]
  · obtain ⟨e,h₁,h₀,w⟩ := exists_edge_δ_eq (D := D) (x.toMap.app _ i₀) p (𝟙_ C)
    exact ⟨e,h₁,h₀,⟨eqToIso w⟩⟩
end CatLib.CategoricalGroup.Pentagon.Diagram
