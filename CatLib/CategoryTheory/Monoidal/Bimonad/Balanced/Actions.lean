/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:14:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Maps

/-! # Multiplication and base actions on the regular induced module -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Balanced
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory ModuleEilenbergWatts
open scoped ModuleCat
universe u v
open scoped TensorProduct
open MulOpposite
variable {k R B : Type u} [CommRing k] [Ring R] [Ring B] [Algebra k R] [Algebra k B]
variable (T : Monad (ModuleCat.{u} B))
local notation "G" => regular B
local notation "A" => T.obj G

def mul (a b : A) : A := (Fibre.extend T (elementEquiv A b)).hom a

def base (x : B) : A := (T.η.app G).hom x

theorem base_map (x : B) : elementEquiv A (base T x) =
    (regularEnd B (op x)).asHom ≫ T.η.app G := by
  have e : elementEquiv G x = (regularEnd B (op x)).asHom := rfl
  rw [← e,element_post]
  rfl

theorem extend_base (x : B) :
    Fibre.extend T (elementEquiv A (base T x)) = right id T.toFunctor x := by
  unfold Fibre.extend right
  erw [base_map,T.map_comp,assoc,T.right_unit,comp_id,id_eq]

theorem mul_base (a : A) (x : B) :
    mul T a (base T x) = (right id T.toFunctor x).hom a := by rw [mul,extend_base]

theorem base_mul (x : B) (a : A) : mul T (base T x) a = x • a := by
  apply (elementEquiv A).injective
  rw [mul,← element_post,base_map,assoc,← regularEnd_comp]
  unfold Fibre.extend
  erw [← T.unit_naturality_assoc,T.left_unit,comp_id]

theorem mul_one (a : A) : mul T a (base T 1) = a := by
  rw [mul_base,right,id_eq,op_one,map_one]
  change (T.map (𝟙 G)).hom a = _
  rw [T.map_id]
  rfl

theorem extend_mul (a b : A) :
    Fibre.extend T (elementEquiv A (mul T a b)) =
      Fibre.extend T (elementEquiv A a) ≫ Fibre.extend T (elementEquiv A b) := by
  rw [mul,← element_post]
  unfold Fibre.extend
  erw [T.map_comp,T.map_comp,assoc,assoc,assoc,T.assoc,T.mu_naturality_assoc (ModuleCat B)]

theorem mul_assoc (a b d : A) : mul T (mul T a b) d = mul T a (mul T b d) := by
  conv => rhs; rw [mul,extend_mul]
  rfl

theorem mul_add [T.toFunctor.Additive] (a b d : A) :
    mul T a (b+d) = mul T a b + mul T a d := by
  unfold mul Fibre.extend
  erw [map_add,Functor.map_add,Preadditive.add_comp]
  rfl

theorem add_mul (a b d : A) : mul T (a+b) d = mul T a d + mul T b d :=
  map_add (Fibre.extend T (elementEquiv A d)).hom a b

end CatLib.Bimonad.Balanced
