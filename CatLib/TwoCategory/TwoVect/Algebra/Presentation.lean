/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:58:57 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra.Comparison
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Bundled versions of the two presentations of a 2Vect algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
universe u
variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Finite semisimple linear categories with bilinear monoidal structure. -/
structure LinearMonoidal where
  base : TwoVect.{u,u+1} k
  [monoidal : MonoidalCategory base.carrier]
  [preadditive : MonoidalPreadditive base.carrier]
  [linear : MonoidalLinear k base.carrier]

attribute [instance] LinearMonoidal.monoidal LinearMonoidal.preadditive LinearMonoidal.linear

/-- A 2-vector space together with an algebra structure. -/
structure AlgebraObject where
  base : TwoVect.{u,u+1} k
  algebra : Algebra base

variable {k}

/-- Restrict multiplication to pure tensors and evaluate the unit on the line. -/
def AlgebraObject.toMonoidal (A : AlgebraObject k) : LinearMonoidal k where
  base := A.base
  monoidal := A.algebra.monoidal
  preadditive := A.algebra.preadditive
  linear := A.algebra.linear

/-- Deligne extension in arity two and linear extension in arity zero. -/
def LinearMonoidal.toAlgebra (M : LinearMonoidal k) : AlgebraObject k :=
  ⟨M.base, ofMonoidal M.base⟩

namespace LinearMonoidal

/-- An equivalence whose forward functor is linear and strong monoidal. -/
structure Comparison (M N : LinearMonoidal k) where
  equiv : M.base.carrier ≌ N.base.carrier
  [monoidal : equiv.functor.Monoidal]
  [additive : equiv.functor.Additive]
  [linear : equiv.functor.Linear k]

attribute [instance] Comparison.monoidal Comparison.additive Comparison.linear

variable {M N P : LinearMonoidal k}

/-- Monoidal identity equivalence. -/
def Comparison.refl (M : LinearMonoidal k) : Comparison M M where
  equiv := CategoryTheory.Equivalence.refl
  monoidal := inferInstanceAs (𝟭 M.base.carrier).Monoidal
  additive := inferInstanceAs (𝟭 M.base.carrier).Additive
  linear := inferInstanceAs ((𝟭 M.base.carrier).Linear k)

/-- Composite of linear monoidal equivalences. -/
def Comparison.trans (e : Comparison M N) (f : Comparison N P) : Comparison M P where
  equiv := e.equiv.trans f.equiv
  monoidal := inferInstanceAs (e.equiv.functor ⋙ f.equiv.functor).Monoidal
  additive := inferInstanceAs (e.equiv.functor ⋙ f.equiv.functor).Additive
  linear := inferInstanceAs ((e.equiv.functor ⋙ f.equiv.functor).Linear k)

/-- The inverse is linear and carries the adjoint monoidal structure. -/
def Comparison.symm (e : Comparison M N) : Comparison N M where
  equiv := e.equiv.symm
  monoidal := e.equiv.inverseMonoidal
  additive := inferInstanceAs e.equiv.inverse.Additive
  linear := inferInstanceAs (e.equiv.inverse.Linear k)

/-- The identity linear equivalence with the monoidal structure given
by the universal comparisons in arities zero and two. -/
def roundTrip (M : LinearMonoidal k) : Comparison M.toAlgebra.toMonoidal M where
  equiv := CategoryTheory.Equivalence.refl
  monoidal := comparisonMonoidal M.base
  additive := inferInstanceAs (𝟭 M.base.carrier).Additive
  linear := inferInstanceAs ((𝟭 M.base.carrier).Linear k)

/-- Strong linear monoidal functors. Every linear functor between the
underlying categories is right exact by semisimplicity. -/
structure Map (M N : LinearMonoidal k) where
  hom : M.base ⟶ N.base
  [monoidal : hom.obj.Monoidal]

attribute [instance] Map.monoidal

/-- The underlying lax monoidal functor, used to specify the 2-cells. -/
def Map.toLax (F : Map M N) : LaxMonoidalFunctor M.base.carrier N.base.carrier :=
  ⟨F.hom.obj, F.monoidal.toLaxMonoidal⟩

/-- The 2-cells are monoidal natural transformations. -/
instance (M N : LinearMonoidal k) : Category (Map M N) :=
  inferInstanceAs (Category (InducedCategory _ (Map.toLax (M := M) (N := N))))

/-- Forget the inverse equivalence. -/
def Comparison.toMap (e : Comparison M N) : Map M N where
  hom := homOf e.equiv.functor
  monoidal := e.monoidal

/-- A strong linear monoidal functor inducing an equivalence of categories. -/
def Map.toComparison (F : Map M N) [F.hom.obj.IsEquivalence] : Comparison M N where
  equiv := F.hom.obj.asEquivalence
  monoidal := F.monoidal
  additive := inferInstanceAs F.hom.obj.Additive
  linear := inferInstanceAs (F.hom.obj.Linear k)

end LinearMonoidal
end CatLib.TwoCategory.TwoVect
