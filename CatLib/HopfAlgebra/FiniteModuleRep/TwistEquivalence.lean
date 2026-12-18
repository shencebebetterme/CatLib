/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:07:00 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.TwistEquivalence
public import CatLib.HopfAlgebra.FiniteModuleRep.Tensor
public import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory

/-! # Twisting the finite-dimensional representation category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory TwistedBy
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
    (J : (H ⊗[k] H)ˣ) (hJ : IsBialgebraTwist k J)

def retagEquivalence : FiniteModuleRep k H ≌ FiniteModuleRep k (TwistedBy J) :=
  CategoryTheory.Equivalence.refl

local notation "F" => CategoryTheory.Equivalence.functor (retagEquivalence J)

def twistTensorIso (X Y : FiniteModuleRep k H) :
    letI := bialgebra J hJ
    (F).obj X ⊗ (F).obj Y ≅ (F).obj (X ⊗ Y) := by
  letI := bialgebra J hJ
  apply isoMk (ModuleRep.tensorActionEquiv J X.asModuleRep Y.asModuleRep).toModuleIso
  exact ModuleRep.comm (ModuleRep.twistTensorIso J hJ X.asModuleRep Y.asModuleRep).hom

/-- Restrict the twist equivalence to finite-dimensional modules. -/
@[instance_reducible] def retagMonoidal :
    letI := bialgebra J hJ
    (F).Monoidal := by
  letI := bialgebra J hJ
  letI := ModuleRep.twistMonoidal J hJ
  let G := (ModuleRep.retagEquivalence J).functor
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := twistTensorIso J hJ
    μIso_hom_natural_left := fun f Y =>
      hom_ext (ModuleCat.hom_ext (ModuleRep.tensorAction_naturality J.val
        ((toAll k H).map f) (𝟙 Y.asModuleRep)))
    μIso_hom_natural_right := fun X f =>
      hom_ext (ModuleCat.hom_ext (ModuleRep.tensorAction_naturality J.val
        (𝟙 X.asModuleRep) ((toAll k H).map f)))
    associativity := fun X Y Z => hom_ext (ModuleCat.hom_ext (LinearMap.ext
      (ModuleRep.tensorator_assoc J hJ X.asModuleRep Y.asModuleRep Z.asModuleRep)))
    left_unitality := fun X => hom_ext
      (congrArg ModuleRep.linear (Functor.LaxMonoidal.left_unitality G X.asModuleRep))
    right_unitality := fun X => hom_ext
      (congrArg ModuleRep.linear (Functor.LaxMonoidal.right_unitality G X.asModuleRep)) }

end CatLib.FiniteModuleRep
