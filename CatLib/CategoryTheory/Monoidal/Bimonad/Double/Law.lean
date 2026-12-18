/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:53:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Upstairs

/-! # The canonical distributive law

The two remaining Beck identities follow by testing linearity of the
centralizer unit and product on free algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonadAlgebras
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C]

structure Distributive (T S : Monad C) extends Lifting T T S.toFunctor where
  unit' (X : C) : T.map (S.η.app X) ≫ cell.app X = S.η.app (T.obj X)
  mul' (X : C) : T.map (S.μ.app X) ≫ cell.app X =
    cell.app (S.obj X) ≫ S.map (cell.app X) ≫ S.μ.app (T.obj X)

namespace Lifting
variable {T S : Monad C} (z : Lifting T T S.toFunctor)

@[reassoc]
theorem free_cell (X : C) :
    T.map (S.map (T.η.app X)) ≫ z.cell.app (T.obj X) ≫ S.map (T.μ.app X) = z.cell.app X := by
  erw [z.natural_assoc (T.η.app X),← S.map_comp,T.right_unit]
  simp

def distributive
    (unit : ∀ M : T.Algebra, T.map (S.η.app M.A) ≫ z.cell.app M.A ≫ S.map M.a =
      M.a ≫ S.η.app M.A)
    (mul : ∀ M : T.Algebra, T.map (S.μ.app M.A) ≫ z.cell.app M.A ≫ S.map M.a =
      (z.cell.app (S.obj M.A) ≫ S.map (z.cell.app M.A ≫ S.map M.a)) ≫ S.μ.app M.A) :
    Distributive T S where
  toLifting := z
  unit' X := by
    have h : T.map (S.η.app (T.obj X)) ≫ z.cell.app (T.obj X) ≫ S.map (T.μ.app X) =
        T.μ.app X ≫ S.η.app (T.obj X) := unit (T.free.obj X)
    erw [← z.free_cell X,← T.map_comp_assoc,← S.unit_naturality C (T.η.app X),
      T.map_comp,assoc,h,T.right_unit_assoc]
  mul' X := by
    have h : T.map (S.μ.app (T.obj X)) ≫ z.cell.app (T.obj X) ≫ S.map (T.μ.app X) =
        (z.cell.app (S.obj (T.obj X)) ≫ S.map (z.cell.app (T.obj X) ≫ S.map (T.μ.app X))) ≫
          S.μ.app (T.obj X) := mul (T.free.obj X)
    conv_lhs =>
      rw [← z.free_cell X,← T.map_comp_assoc]
    erw [← S.μ.naturality (T.η.app X),T.map_comp,assoc,h,assoc,
      z.natural_assoc (S.map (T.η.app X)),← S.map_comp_assoc,z.free_cell X]
    rfl

end Lifting
end CatLib.MonadAlgebras

namespace CatLib.HopfDouble
open CategoryTheory Bimonad MonadAlgebras
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsBimonad T]
namespace Relative
variable (P : Relative T.forget) [RigidCategory C] [RigidCategory T.Algebra]

def law : Distributive T P.monad :=
  Lifting.distributive (S := P.monad) P.lifting P.unit_linear P.mul_linear

instance invertible : IsIso P.law.cell := P.exchange.isIso_hom

end Relative
end CatLib.HopfDouble
