/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:06:32 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Unary
public import CatLib.CategoryTheory.Monoidal.TensorNerve.First


/-! # Degrees one and two on bare modules and pairs

Empty tensor factors are removed explicitly. On pairs of modules every
binary natural transformation acts by a single tensor via the external action.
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

variable (k H)

def unaryOperator : H ≃ₐ[k] End U :=
  (unary k H).trans ((equiv k H 1).trans (Low.oneAlg U k).symm)

def binaryOperator : T₂ ≃ₐ[k] End (two (ofMonoidal 𝒱) U) :=
  (binary k H).trans ((equiv k H 2).trans (Low.twoAlg U k).symm)

variable {k H}

theorem unary_end (a : H) :
    equiv k H 1 (unary k H a) = Low.oneEnd U (unaryOperator k H a) :=
  ((Low.oneAlg U k).apply_symm_apply _).symm

theorem unaryOperator_app (a : H) (X : 𝒞) :
    (unaryOperator k H a).asHom.app X = (X.ρ a).asHom := by
  let t : End U := End.of {
    app Y := (Y.ρ a).asHom
    naturality _ _ f := (comm f a).symm }
  suffices p : unaryOperator k H a = t by rw [p]
  apply (Low.oneEnd U).injective
  rw [← unary_end, ← diagonal_one]
  apply cochain_ext
  intro Y
  rw [Low.unary_app]
  exact representation_diagonal a Y

theorem binary_end (p : T₂) :
    equiv k H 2 (binary k H p) = Low.twoEnd U (binaryOperator k H p) :=
  ((Low.twoAlg U k).apply_symm_apply _).symm

theorem binaryOperator_tmul (a b : H) :
    binaryOperator k H (a ⊗ₜ[k] b) =
      Low.leftEnd U (unaryOperator k H b) * Low.rightEnd U (unaryOperator k H a) := by
  apply (Low.twoEnd U).injective
  rw [← binary_end, ← unary_product, map_mul, map_mul, ← Low.unary_zero, ← Low.unary_two,
    ← unary_end, ← unary_end]
  exact congrArg₂ (· * ·)
    (equiv_barAct (δ (n := 1) 0).toOrderHom (unary k H b))
    (equiv_barAct (δ (n := 1) 2).toOrderHom (unary k H a))

theorem binaryOperator_app (p : T₂) (X Y : 𝒞) :
    (binaryOperator k H p).asHom.app (X,Y) = ((external X Y).ρ p).asHom := by
  induction p using TensorProduct.inductionOn with
  | tmul a b =>
    rw [binaryOperator_tmul, End.mul_asHom, NatTrans.comp_app, Low.left, Low.right,
      unaryOperator_app, unaryOperator_app, external_tmul]
    exact (tensorHom_def _ _).symm
  | add p q hp hq =>
    rw [map_add, map_add, End.add_asHom, End.add_asHom, NatTrans.app_add, hp, hq]

end CatLib.ModuleObjects.Diagonal.Bar.Change
