/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:54:23 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Shape

/-! # The near-group blocks of an arbitrary associator -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

/-! The first seven blocks are scalars. -/

def ggg (g h a : G) := R.F (ℓ g) (ℓ h) (ℓ a) (ℓ (g+h+a))
    (ℓ (g+h),u,u) (ℓ (h+a),u,u)

def ggX (g h : G) := R.F (ℓ g) (ℓ h) X X (ℓ (g+h),u,u) (X,u,u)

def gXg (g h : G) := R.F (ℓ g) X (ℓ h) X (X,u,u) (X,u,u)

def Xgg (g h : G) := R.F X (ℓ g) (ℓ h) X (X,u,u) (ℓ (g+h),u,u)

def gXX (g h : G) := R.F (ℓ g) X X (ℓ h) (X,u,u) (ℓ (h-g),u,u)

def XgX (g h : G) := R.F X (ℓ g) X (ℓ h) (X,u,u) (X,u,u)

def XXg (g h : G) := R.F X X (ℓ g) (ℓ h) (ℓ (h-g),u,u) (X,u,u)

/-- The left action on the repeated channel. -/
def left (g : G) : Matrix M M k := Matrix.of fun i j => R.F (ℓ g) X X X (X,u,i) (X,j,u)

/-- The middle action on the repeated channel. -/
def middle (g : G) : Matrix M M k := Matrix.of fun i j => R.F X (ℓ g) X X (X,u,i) (X,u,j)

/-- The right action on the repeated channel. -/
def right (g : G) : Matrix M M k := Matrix.of fun i j => R.F X X (ℓ g) X (X,i,u) (X,u,j)

/-- Triple of exceptional lines with an invertible target. -/
def rotation (g : G) : Matrix M M k := Matrix.of fun i j => R.F X X X (ℓ g) (X,i,u) (X,j,u)

/-! Four blocks of the exceptional recoupling. -/

def cross (g h : G) := R.F X X X X (ℓ g,u,u) (ℓ h,u,u)

def cup (g : G) : Matrix M M k := Matrix.of fun i j => R.F X X X X (ℓ g,u,u) (X,i,j)

def cap (g : G) : Matrix M M k := Matrix.of fun i j => R.F X X X X (X,i,j) (ℓ g,u,u)

def core (i j r l : M) := R.F X X X X (X,i,j) (X,r,l)

/-- The seven scalar blocks determine the one-dimensional part of
the associator. -/
structure Normal : Prop where
  ggg (g h a) : S.ggg R g h a = 1
  ggX (g h) : S.ggX R g h = 1
  Xgg (g h) : S.Xgg R g h = 1
  gXX (g h) : S.gXX R g h = 1
  XXg (g h) : S.XXg R g h = 1

end CatLib.FusionMultiplicity.NearGroup
