/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:07:06 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Change.Operators
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Change.Forgetful
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Classes
public import CatLib.CategoryTheory.Monoidal.TensorNerve.PowerClasses


/-! # The twisting cocycle of the changed tensorator

Under the tensor-power comparison, the class of the changed monoidal
structure is the class of the original tensor x.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Change
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
open TensorReassociation Twisting
variable (x : (H ⊗[k] H)ˣ) (h : TwistEquation k x)
local notation "b" => (inferInstance : CategoryTheory.Functor.Monoidal U)

/-- Regard the twisted structure on the original underlying functor. -/
@[instance_reducible] def structureAt : (U).Monoidal := inferInstanceAs (twisted 𝒱 x h).Monoidal

theorem twisting_operator :
    (Twisting.monoidalEquiv b (structureAt x h)).val.toEnd =
      binaryOperator k H x.val := by
  apply End.ext
  apply NatTrans.ext
  funext P
  obtain ⟨X,Y⟩ := P
  rw [binaryOperator_app]
  change 𝟙 (external X Y).obj ≫ ((external X Y).ρ x.val).asHom ≫ 𝟙 _ = _
  rw [id_comp, comp_id]

theorem twisting_cocycle :
    autPower U 2 (Low.twoAut U (Twisting.monoidalEquiv b (structureAt x h)).val) =
      (groupComparison k H).app ⦋2⦌ (binaryUnit k H x) := by
  apply aut_toEnd_injective
  rw [autPower_toEnd U 2 k]
  exact congrArg (endPower U 2 k) ((congrArg (Low.twoEnd U) (twisting_operator x h)).trans
    (binary_end x.val).symm)

theorem structure_class :
    Low.powerStructures U (Quotient.mk _ (structureAt x h)) =
      classes k H (Cosimplicial.classOf (groupComm k H) (le_refl 1)
        ⟨binaryUnit k H x, (binary_cycle _).mpr h⟩) := by
  rw [Low.powerStructures_apply]
  exact congrArg (Cosimplicial.classOf (group_one_commutative U) (le_refl 1))
    (Subtype.ext (twisting_cocycle x h))

theorem normalized_class (t : Twist k H) :
    Low.powerStructures U (Quotient.mk _ (structureAt t.val t.property.1)) = twistClass t :=
  structure_class t.val t.property.1

end CatLib.ModuleObjects.Diagonal.Bar.Change
