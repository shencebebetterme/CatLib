/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.CategoryTheory.SingleObj

@[expose] public section

/-! # Pointed geometric realization

Pointed spaces form the under category of a one-point space. Homotopy
relative to that point is a congruence, so pointed homotopy classes compose.
-/

noncomputable section

open CategoryTheory Simplicial
universe u

namespace CatLib

/-- Topological spaces with a chosen point. -/
abbrev PointedTopCat : Type (u + 1) := Under (TopCat.of PUnit.{u + 1})

namespace PointedTopCat

def pt (X : PointedTopCat.{u}) : X.right := X.hom.hom PUnit.unit

def of (X : Type u) [TopologicalSpace X] (x : X) : PointedTopCat.{u} :=
  Under.mk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x))

variable {X Y : PointedTopCat.{u}}

theorem map_pt (f : X ⟶ Y) : f.right X.pt = Y.pt :=
  congrArg (fun h => h.hom PUnit.unit) (Under.w f)

/-- A homotopy of pointed maps fixes the base point throughout. -/
def homotopic : HomRel PointedTopCat.{u} := fun ⦃X _⦄ f g ↦
  f.right.hom.HomotopicRel g.right.hom {X.pt}

instance : Congruence homotopic.{u} where
  equivalence := ⟨fun _ => .refl _, fun h => ContinuousMap.HomotopicRel.symm h,
    fun h h' => ContinuousMap.HomotopicRel.trans h h'⟩
  comp_left f _ _ h := by
    obtain ⟨H⟩ := h
    refine ⟨⟨H.toHomotopy.comp (.refl f.right.hom), fun t x hx => ?_⟩⟩
    obtain rfl : x = _ := hx
    exact H.eq_fst t (map_pt f)
  comp_right g h := ContinuousMap.HomotopicRel.comp_continuousMap h g.right.hom

end PointedTopCat

/-- Morphisms in the pointed homotopy category. -/
abbrev PointedHomotopyClasses (X Y : PointedTopCat.{u}) : Type u :=
  (Quotient.functor PointedTopCat.homotopic).obj X ⟶
    (Quotient.functor PointedTopCat.homotopic).obj Y

namespace PointedTopCat

variable {X Y : PointedTopCat.{u}}

/-- The class of a pointed map. -/
def homotopyClass (f : X ⟶ Y) : PointedHomotopyClasses X Y :=
  (Quotient.functor homotopic).map f

theorem homotopyClass_eq_iff (f g : X ⟶ Y) :
    homotopyClass f = homotopyClass g ↔ f.right.hom.HomotopicRel g.right.hom {X.pt} :=
  Quotient.functor_map_eq_iff _ f g

theorem homotopyClass_surjective : Function.Surjective (homotopyClass (X := X) (Y := Y)) :=
  (Quotient.functor homotopic).map_surjective

end PointedTopCat

end CatLib

/-- The point in the geometric realization determined by a vertex. -/
def SSet.realizationPoint {X : SSet.{u}} (v : X _⦋0⦌) : SSet.toTop.obj X :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm v)).hom default

/-- Geometric realization with a specified base vertex. -/
def SSet.pointedRealization {X : SSet.{u}} (v : X _⦋0⦌) : CatLib.PointedTopCat.{u} :=
  CatLib.PointedTopCat.of (SSet.toTop.obj X) (SSet.realizationPoint v)

/-- The classifying space of a group, based at the unique object of its nerve. -/
def CatLib.nerveClassifyingSpace (G : Type u) [Group G] : CatLib.PointedTopCat.{u} :=
  SSet.pointedRealization (X := nerve (SingleObj G)) (ComposableArrows.mk₀ (SingleObj.star G))
