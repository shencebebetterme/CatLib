/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:01:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedBicategory
public import CatLib.FusionCategory.Grading.CrossedSystemFrame
public import CatLib.TwoCategory.TwoVect.Module.Induced

/-! # Biequivalence for coherent outer actions with functors on the crossed products -/

@[expose] public section
noncomputable section
namespace CatLib.LinearGrading
open CategoryTheory MonoidalCategory Limits
set_option maxHeartbeats 1400000
universe u
variable (k G : Type u) [Field k] [Group G]
set_option backward.isDefEq.respectTransparency false

open TwoCategory

/-- An abelian tensor category with a linear coherent outer action. -/
structure OuterSystem where
  base : Type (u+1)
  [cat : Category.{u} base]
  [ab : Abelian base]
  [linear : Linear k base]
  [mon : MonoidalCategory base]
  [add : MonoidalPreadditive base]
  [bilinear : MonoidalLinear k base]
  axioms : TensorAxioms k base
  action : CrossedSystem.LinearData k G base

namespace OuterSystem
attribute [instance] cat ab linear mon add bilinear
variable {k G}

/-- Realization by adjoining sums of homogeneous pairs. -/
def realize (P : OuterSystem k G) : CrossedCategory k G where
  carrier := Mat_ P.action.Part
  grading := P.action.linearGrading
  strong := P.action.crossed
  axioms := by
    let (X : P.base) : PreservesFiniteLimits (tensorLeft X) := (P.axioms.left X).1
    let (X : P.base) : PreservesFiniteColimits (tensorLeft X) := (P.axioms.left X).2
    let (X : P.base) : PreservesFiniteLimits (tensorRight X) := (P.axioms.right X).1
    let (X : P.base) : PreservesFiniteColimits (tensorRight X) := (P.axioms.right X).2
    exact ⟨P.action.scalars P.axioms.scalars,P.action.exact_left,P.action.exact_right⟩

/-- The presentation with graded functors on the completed crossed products.
The hom groupoids can equivalently be evaluated on pairs. -/
instance : Bicategory (OuterSystem k G) :=
  inducedBicategory (realize (k := k) (G := G))

def extract (C : CrossedCategory k G) : OuterSystem k G where
  base := C.grading.Component 1
  axioms := C.grading.neutral_axioms C.axioms
  action := C.strong.frame.reduced

def counit (C : CrossedCategory k G) : Bicategory.Equivalence (realize (extract C)) C :=
  CrossedCategory.ofGraded C.strong.frame.recover

variable (k G)

def projection : StrictPseudofunctor (OuterSystem k G) (CrossedCategory k G) :=
  inducedProjection realize

theorem projection_biequivalent : IsBiequivalence (projection k G).toPseudofunctor where
  onHom X Y := inferInstanceAs (𝟭 (X.realize ⟶ Y.realize)).IsEquivalence
  onObjects C := ⟨extract C,⟨counit C⟩⟩

def biequivalence : Biequivalence (OuterSystem k G) (CrossedCategory k G) :=
  ⟨(projection k G).toPseudofunctor, projection_biequivalent k G⟩

variable {k G}

def onPairs (X Y : OuterSystem k G) :
    (X ⟶ Y) ≌ X.action.presentation.Maps Y.realize.grading :=
  X.action.presentation.gradedMapEquivalence Y.realize.grading

/-- Generator description of the hom groupoid out of an extracted system. -/
def fromExtracted (X Y : CrossedCategory k G) :
    (extract X).action.Mapping Y.grading ≌ (X ⟶ Y) :=
  X.strong.frame.generatorEquivalence Y.grading

end OuterSystem

end CatLib.LinearGrading
