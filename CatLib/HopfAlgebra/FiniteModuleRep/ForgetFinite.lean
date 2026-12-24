/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:26:47 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import CatLib.HopfAlgebra.FiniteModuleRep.Abelian
public import CatLib.Models.FiniteVectorSpaces

/-! # The canonical fiber functor on finite representations
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H]

section Algebra
variable [Algebra k H]

/-- The forgetful functor with values in finite-dimensional vector spaces. -/
def forgetFinite : FiniteModuleRep k H ⥤ FGModuleCat.{u} k where
  obj X := ⟨X.V, X.finite⟩
  map f := InducedCategory.homMk f.hom

instance : (forgetFinite k H).Faithful where
  map_injective h := hom_ext (congrArg (fun f => f.hom) h)

instance : (forgetFinite k H).Additive where
  map_add := by intros; rfl

instance : (forgetFinite k H).Linear k where
  map_smul _ _ := rfl

private abbrev inclusion (k : Type u) [Field k] := forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)

instance : PreservesFiniteColimits (forgetFinite k H) := by
  have : PreservesFiniteColimits (forgetFinite k H ⋙ inclusion k) :=
    forget_preservesFiniteColimits k H
  exact preservesFiniteColimits_of_reflects_of_preserves _ (inclusion k)

instance : PreservesFiniteLimits (forgetFinite k H) := by
  have : PreservesFiniteLimits (forgetFinite k H ⋙ inclusion k) :=
    forget_preservesFiniteLimits k H
  exact preservesFiniteLimits_of_reflects_of_preserves _ (inclusion k)

end Algebra

open Functor.LaxMonoidal
variable [Bialgebra k H]

/-- Its structure maps are identities on the underlying vector spaces. -/
instance : (forgetFinite k H).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := InducedCategory.isoMk (Functor.Monoidal.εIso (forget k H))
  μIso := fun X Y => InducedCategory.isoMk (Functor.Monoidal.μIso (forget k H) X Y)
  μIso_hom_natural_left := fun f X => InducedCategory.hom_ext (μ_natural_left (forget k H) f X)
  μIso_hom_natural_right := fun X f => InducedCategory.hom_ext (μ_natural_right (forget k H) X f)
  associativity := fun X Y Z => InducedCategory.hom_ext (associativity (forget k H) X Y Z)
  left_unitality := fun X => InducedCategory.hom_ext (left_unitality (forget k H) X)
  right_unitality := fun X => InducedCategory.hom_ext (right_unitality (forget k H) X) }

end CatLib.FiniteModuleRep
