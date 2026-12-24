/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:41:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.MultifusionMaschke
public import CatLib.TensorCategory.Center.Finite
public import CatLib.FusionCategory.Center.Semisimplicity

/-! # Multifusion structure on the Drinfeld center -/

public section
namespace CatLib
open CategoryTheory FusionCenter
attribute [local instance] centerRigid

/-- In characteristic zero the center of a multifusion category is
multifusion, even when the category is decomposable. -/
theorem multifusionCategory_center (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory k C] :
    IsMultifusionCategory k (Center C) := by
  let := MultifusionCategory.ofExisting k C
  let := CentralEnd.finiteMultitensor k C
  let := CentralEnd.finiteAbelian k C
  exact { semisimple := fun X =>
    semisimple_of_injectives (injective_of_multifusion k) (LocallyFinite.finite_length (k := k) X) }

end CatLib
