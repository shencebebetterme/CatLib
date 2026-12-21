/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:47:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Square
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.BimonadInverse
public import CatLib.TensorCategory.Distinguished.RadfordUnitComparison

/-! # Compatibility of the square with the comonoidal structure -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Sovereign
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

open MonadAlgebras Element FusionCenter CategoryTheory.Adjunction
variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T) (p : PivotalStructure C)

open Cross Radford Functor.LaxMonoidal

@[instance_reducible] def strong : (dd l r).Monoidal :=
  letI := preferred l r
  rightCoherent.monoidal doubleDualUnit

attribute [local instance] strong

theorem strong_unit :
    ε (dd l r) = (by
      let := preferred l r
      exact (doubleDualUnit (C := T.Algebra)).hom) := by
  let := preferred l r
  exact (rightCoherent.monoidal_ε (doubleDualUnit (C := T.Algebra))).trans
    (congrArg Iso.hom right_unit_eq)

instance isMonoidal : (triangle l r p).hom.IsMonoidal where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε,strong_unit]
    change 𝟙 _ ≫ p.iso.hom.app (𝟙_ C) = 𝟙 _ ≫ (doubleDualUnit (C := C)).hom
    rw [pivotal_unit_component]
    rfl
  tensor M N := by
    rw [Functor.LaxMonoidal.comp_μ]
    change 𝟙 _ ≫ p.iso.hom.app (M.A ⊗ N.A) =
      (p.iso.hom.app M.A ⊗ₘ p.iso.hom.app N.A) ≫ 𝟙 _ ≫ (doubleDualTensor M.A N.A).hom
    rw [id_comp,id_comp,p.tensor]

theorem bimonad : IsBimonadHom (square l r p) := by
  have t : IsBimonadHom (adjToMonadIso T).inv := by
    constructor
    · change 𝟙 _ ≫ η T.toFunctor ≫ 𝟙 _ = η T.toFunctor
      rw [id_comp,comp_id]
    · intro X Y
      change 𝟙 _ ≫ δ T.toFunctor X Y ≫ 𝟙 _ = δ T.toFunctor X Y ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      rw [id_comp,id_tensorHom_id]
  exact t.comp ((bimonadMap T.adj T.adj (dd l r) (triangle l r p)).comp (roundTrip T))

end CatLib.Bimonad.Sovereign
