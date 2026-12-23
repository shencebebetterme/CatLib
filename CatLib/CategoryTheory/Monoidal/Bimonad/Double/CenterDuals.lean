/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:25:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.RestrictionTest
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.DualCrossings

/-! # One-sided rigidity of the relative center without centralizability -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C}
local notation "F" => T.toFunctor
local notation "μ₀" => T.μ.app
local notation "η₀" => T.η.app
variable [IsBimonad T]
open Functor.OplaxMonoidal IsBimonad
variable {X Y Z U V W : C}
open Bimonad
set_option maxHeartbeats 650000
variable [RightRigidCategory C] [LeftRigidCategory C]

namespace Object
variable (M : Object T.toFunctor)

section
variable (s : RightAntipode T)

theorem matchR : Matches (T := T) M.p (dualR (Y := M.Xᘁ) s M.p) :=
  acrossR_all s _ M.unit M.tensor

def rightDual : Object (F) where
  X := M.Xᘁ
  p := dualR s M.p
  unit := ((M.matchR s).right M.unit M.tensor).1
  tensor := ((M.matchR s).right M.unit M.tensor).2

@[instance_reducible]
def pairingR : ExactPairing M (M.rightDual s) :=
  let : ExactPairing M.X (M.rightDual s).X := HasRightDual.exact (X := M.X)
  Matches.pairing (M := M) (N := M.rightDual s) (M.matchR s)

@[instance_reducible]
def rightRigid : RightRigidCategory (Object (F)) where
  rightDual M := @HasRightDual.mk _ _ _ _ (M.rightDual s) (M.pairingR s)

end

section
variable (s : LeftAntipode T)

theorem matchL : Matches (T := T) (dualL (Y := ᘁM.X) s M.p) M.p :=
  acrossL_all s _ M.unit M.tensor

def leftDual : Object (F) where
  X := ᘁM.X
  p := dualL s M.p
  unit := ((M.matchL s).left M.unit M.tensor).1
  tensor := ((M.matchL s).left M.unit M.tensor).2

@[instance_reducible]
def pairingL : ExactPairing (M.leftDual s) M :=
  let : ExactPairing (M.leftDual s).X M.X := HasLeftDual.exact (Y := M.X)
  Matches.pairing (M := M.leftDual s) (N := M) (M.matchL s)

@[instance_reducible]
def leftRigid : LeftRigidCategory (Object (F)) where
  leftDual M := @HasLeftDual.mk _ _ _ _ (M.leftDual s) (M.pairingL s)

end

/-- Proposition 5.9. No existence of coends is required. -/
@[instance_reducible]
def rigid (s : LeftAntipode T) (t : RightAntipode T) : RigidCategory (Object (F)) where
  toRightRigidCategory := rightRigid t
  toLeftRigidCategory := leftRigid s

end Object
end Centralizer
end CatLib.HopfDouble
