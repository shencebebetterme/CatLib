/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:49:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.Continuity


/-! # Right multiplication on the regular module and evaluation at one
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Preadditive C]

open ModuleEilenbergWatts
variable (S)

abbrev regular := ModuleCat.of S S

variable {S}

def rmul (a : S) : regular S ⟶ regular S :=
  ModuleCat.ofHom (LinearMap.mulRight S a)

theorem rmul_apply (a b : S) : rmul a b = b*a := rfl

theorem rmul_mul (a b : S) : rmul (a*b) = rmul a ≫ rmul b :=
  ModuleCat.hom_ext (LinearMap.ext fun r => (mul_assoc r a b).symm)

theorem rmul_one : rmul (1 : S) = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun r => mul_one (show S from r))

theorem rmul_add (a b : S) : rmul (a+b) = rmul a + rmul b :=
  ModuleCat.hom_ext (LinearMap.ext fun r => mul_add (show S from r) a b)

theorem rmul_zero : rmul (0 : S) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun r => mul_zero (show S from r))

theorem rmul_element {X : ModuleCat.{u} S} (a : S) (x : X) :
    rmul a ≫ element x = element (a • x) :=
  ModuleCat.hom_ext (LinearMap.ext fun r => mul_smul (show S from r) a x)

/-- A linear map out of the regular module is determined by the image of one. -/
def evalOne (X : ModuleCat.{u} S) : (regular S ⟶ X) ≃+ X :=
  ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf S ℤ X).toAddEquiv

theorem evalOne_apply (X : ModuleCat.{u} S) (f : regular S ⟶ X) :
    evalOne X f = f (1 : S) := rfl

theorem evalOne_symm (X : ModuleCat.{u} S) (x : X) : (evalOne X).symm x = element x := rfl

theorem evalOne_rmul {X : ModuleCat.{u} S} (a : S) (f : regular S ⟶ X) :
    evalOne X (rmul a ≫ f) = a • evalOne X f := by
  change f ((1 : S)*a) = a • f (1 : S)
  simpa using map_smul f.hom a (1 : S)

variable (L : ModuleCat.{u} S ⥤ C) [L.Additive]

/-- Applying an additive functor to right multiplication defines a right
action on its value at the regular module. -/
def rightAction : S →+* (End (L.obj (regular S)))ᵐᵒᵖ where
  toFun a := MulOpposite.op (End.of (L.map (rmul a)))
  map_one' := by rw [rmul_one, L.map_id]; rfl
  map_mul' x y := by rw [rmul_mul, L.map_comp]; rfl
  map_zero' := by rw [rmul_zero, L.map_zero]; rfl
  map_add' x y := by rw [rmul_add, L.map_add]; rfl

end CatLib.Watts
