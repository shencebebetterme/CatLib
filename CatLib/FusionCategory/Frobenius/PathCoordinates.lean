/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:00:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SingularSquare

/-! # Coordinates for parallel transport and unbased maps of spaces -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open CategoryTheory
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z w : X}

open Path.Homotopic
variable {G : Type} [Group G]
local notation "Q" => Path.Homotopic.Quotient

structure Transport (X : Type) [TopologicalSpace X] (G : Type) [Group G] where
  label : ∀ {x y : X}, Q x y → G
  refl : ∀ x, label (Path.Homotopic.Quotient.refl x) = 1
  trans : ∀ {x y z : X} (p : Q x y) (q : Q y z),
    label (p.trans q) = label q * label p

namespace Transport
variable (T : Transport X G)

def along (p : Path x y) : G := T.label (Path.Homotopic.Quotient.mk p)

@[simp] theorem along_refl (x : X) : T.along (Path.refl x) = 1 := T.refl x

@[simp] theorem along_trans (p : Path x y) (q : Path y z) :
    T.along (p.trans q) = T.along q * T.along p :=
  T.trans (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk q)

theorem along_homotopic {p q : Path x y} (h : p.Homotopic q) : T.along p = T.along q :=
  congrArg T.label (Path.Homotopic.Quotient.eq.mpr h)

def loops (o : X) : FundamentalGroup X o →* G where
  toFun p := T.label p.toPath
  map_one' := T.refl _
  map_mul' _ _ := T.trans _ _

def pull (f : C(Y,X)) : Transport Y G where
  label p := T.label (p.map f)
  refl _ := T.refl _
  trans p q := by
    induction p with | mk p =>
    induction q with | mk q =>
    rw [← Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.mk_map,Path.map_trans,Path.Homotopic.Quotient.mk_trans,T.trans]
    rfl

@[simp] theorem pull_along (f : C(Y,X)) {a b : Y} (p : Path a b) :
    (T.pull f).along p = T.along (p.map f.continuous) := rfl

variable [PathConnectedSpace X]

def arm (o x : X) : Q o x :=
  if h : x = o then (Path.Homotopic.Quotient.refl o).cast rfl h
  else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath o x)

@[simp] theorem arm_base (o : X) : arm o o = Path.Homotopic.Quotient.refl o := by simp [arm]

/-- Follow the chosen path from the basepoint, traverse the edge and
return along the chosen path at the other endpoint. -/
def based (o : X) : Transport X (FundamentalGroup X o) where
  label := fun {x y} p => FundamentalGroup.fromPath (((arm o x).trans p).trans (arm o y).symm)
  refl x := by
    apply CategoryTheory.End.ext
    change ((arm o x).trans (Path.Homotopic.Quotient.refl x)).trans (arm o x).symm = Path.Homotopic.Quotient.refl o
    rw [Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]
  trans := by
    intro x y z p q
    apply CategoryTheory.End.ext
    change ((arm o x).trans (p.trans q)).trans (arm o z).symm =
      (((arm o x).trans p).trans (arm o y).symm).trans
        (((arm o y).trans q).trans (arm o z).symm)
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (arm o y).symm (arm o y),Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]

theorem based_loop (o : X) (p : Path o o) :
    (based o).along p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
  apply CategoryTheory.End.ext
  change ((arm o o).trans (Path.Homotopic.Quotient.mk p)).trans (arm o o).symm = Path.Homotopic.Quotient.mk p
  rw [arm_base,Path.Homotopic.Quotient.refl_trans]
  exact Path.Homotopic.Quotient.trans_refl _

end Transport

end CatLib.Frobenius.PathGeometry
