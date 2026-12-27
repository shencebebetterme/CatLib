/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:37:47 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.ModularObject
public import CatLib.TensorCategory.Distinguished.RadfordUnitComparison
public import CatLib.TensorCategory.Distinguished.CrossingInverse

/-! # The modular object under equivalence and the Radford formula -/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Category Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]

variable (k C)
local notation "M" => modular k C

variable {C} in
theorem modular_equivalence {D : Type*} [Category* D] [FiniteMultitensorCategory k D]
    (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    (i : e.functor.obj (𝟙_ C) ≅ 𝟙_ D) :
    Nonempty (e.functor.obj (modular k C) ≅ modular k D) := by
  let j := e.counitIso.app (modular k D)
  let h := Pairing.transportAlong k e i j (modularPair k D)
  obtain ⟨g⟩ := (modularPair k C).unique h
  exact ⟨e.functor.mapIso g ≪≫ j⟩

def modularCrossing : Crossing (leftTensorator C) (rightTensorator C) M :=
  let t := modularPair k C
  ⟨t.component,t.component_natural,t.component_tensor⟩

def modularIso : doubleDual C ≅ doubleLeftDual C ⋙ tensorLeft (Mᘁ : C) ⋙ tensorRight M :=
  (modularCrossing k C).conjugationIso (modular_invertible k C)

def modularMonoidal :
    MonoidalComparison (rightTensorator C) (conjugationTensor (leftTensorator C)
      (modular_invertible k C)) (modularIso k C) :=
  (modularCrossing k C).conjugationMonoidal (modular_invertible k C) rightCoherent
    FusionCenter.doubleDualUnit

/-- (3.25), with the modular object on the left. -/
def modularLeft :
    doubleLeftDual C ≅ doubleDual C ⋙ tensorLeft M ⋙ tensorRight (Mᘁ : C) :=
  (modularCrossing k C).wrap (modular_invertible k C) (Mᘁ : C)

end CatLib.Radford
