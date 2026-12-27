/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:30:58 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Modules
public import CatLib.HopfAlgebra.ModuleRep.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.RingTheory.Flat.CategoryTheory

/-! # Exact diagonal tensor products of modules

Transport the tensor product of representations to the ordinary category
of modules. Restriction of scalars to the ground field reflects exactness.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H]

/-- Left modules with the tensor structure induced by the coproduct.
The type synonym keeps this tensor structure separate from tensor over H. -/
abbrev Diagonal := Monoidal.Transported (moduleEquivalence k H)

namespace Diagonal
set_option backward.inferInstanceAs.wrap false

instance : Preadditive (Diagonal k H) := inferInstanceAs (Preadditive (ModuleCat.{u} H))
instance : Linear k (Diagonal k H) := inferInstanceAs (Linear k (ModuleCat.{u} H))
instance : Abelian (Diagonal k H) := inferInstanceAs (Abelian (ModuleCat.{u} H))
instance [Small.{u} H] : EnoughProjectives (Diagonal k H) :=
  inferInstanceAs (EnoughProjectives (ModuleCat.{u} H))
instance [Small.{u} H] : HasExt.{u} (Diagonal k H) :=
  inferInstanceAs (HasExt.{u} (ModuleCat.{u} H))

/-- Forget the action, retaining the underlying vector space. -/
abbrev forget : Diagonal k H ⥤ ModuleCat.{u} k :=
  (Monoidal.equivalenceTransported (moduleEquivalence k H)).inverse ⋙ ModuleRep.forget k H

instance : (forget k H).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u} (algebraMap k H)).Additive

instance : (forget k H).Linear k where
  map_smul := by intros; rfl

instance : (forget k H).ReflectsIsomorphisms :=
  inferInstanceAs (ModuleCat.restrictScalars.{u} (algebraMap k H)).ReflectsIsomorphisms

instance : PreservesFiniteLimits (forget k H) :=
  inferInstanceAs (PreservesFiniteLimits (ModuleCat.restrictScalars.{u} (algebraMap k H)))

instance : PreservesFiniteColimits (forget k H) :=
  inferInstanceAs (PreservesFiniteColimits (ModuleCat.restrictScalars.{u} (algebraMap k H)))

instance : MonoidalPreadditive (Diagonal k H) :=
  monoidalPreadditive_of_faithful (forget k H)

instance : MonoidalLinear k (Diagonal k H) :=
  MonoidalLinear.ofFaithful k (forget k H)

variable {k H} (X : Diagonal k H)
instance : PreservesFiniteLimits (tensorLeft X) := by
  have : PreservesFiniteLimits (tensorLeft X ⋙ forget k H) :=
    preservesFiniteLimits_of_natIso (Functor.Monoidal.commTensorLeft (forget k H) X)
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget k H)

instance : PreservesFiniteLimits (tensorRight X) := by
  have : PreservesFiniteLimits (tensorRight X ⋙ forget k H) :=
    preservesFiniteLimits_of_natIso (Functor.Monoidal.commTensorRight (forget k H) X)
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget k H)

instance : PreservesFiniteColimits (tensorLeft X) := by
  have : PreservesFiniteColimits (tensorLeft X ⋙ forget k H) :=
    preservesFiniteColimits_of_natIso (Functor.Monoidal.commTensorLeft (forget k H) X)
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget k H)

instance : PreservesFiniteColimits (tensorRight X) := by
  have : PreservesFiniteColimits (tensorRight ((forget k H).obj X)) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
  have : PreservesFiniteColimits (tensorRight X ⋙ forget k H) :=
    preservesFiniteColimits_of_natIso (Functor.Monoidal.commTensorRight (forget k H) X)
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget k H)

end Diagonal
end CatLib.ModuleRep
