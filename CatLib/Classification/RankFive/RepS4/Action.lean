/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:23:02 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Marking
public import CatLib.FusionCategory.Pointed.Braided.EquivariantRibbon
public import CatLib.GroupTheory.GeneralizedDihedral
public import CatLib.GroupTheory.PrimeProduct.Centerless

/-! # The full triangle action on the two triality planes

The order-three action on the four lines extends to the six
symmetries. Its two rotations contract the coherence obstructions
even though the orders of the two groups are not coprime.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
open RankFour.RepA4
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- The acting group in rotation and reflection coordinates. -/
abbrev Triangle := GeneralizedDihedral Three

instance : Fintype Triangle := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

theorem order : Nat.card Triangle = 6 := by
  rw [← Nat.card_congr SemidirectProduct.equivProd.symm, Nat.card_prod, show Nat.card Three = 3 from Shape.cyclicThree.card]
  rw [show Nat.card GeneralizedDihedral.Two = 2 from Shape.cyclicTwo.card]

def rotations : Three →* Triangle := SemidirectProduct.inl
def turn : Triangle := rotations (Cyclic.gen 3)
def mirror : Triangle := ⟨1,GeneralizedDihedral.flip⟩

def reflection : MulAut Klein := Shape.kleinFour.aut (1 : Fin 6)

def move : Triangle →* MulAut Klein where
  toFun g := rotate g.left *
    (if g.right = 1 then 1 else reflection)
  map_one' := by apply MulEquiv.ext; intro a; revert a; decide +kernel
  map_mul' g h := by apply MulEquiv.ext; intro a; revert g h a; decide +kernel

theorem stable : ∀ g : Triangle, g⁻¹ * turn * g = turn ∨ g⁻¹ * turn * g = turn⁻¹ := by
  decide +kernel

theorem sum : ∀ a : Klein, move turn a * move turn⁻¹ a = a ^ 3 := by decide +kernel

def symmetry (b : Bool) : IsometricAction Triangle (cocycle b) where
  onDegrees := move
  isometry g a := by simp [RankFour.RepA4.diagonal]
  averaging := .pair turn stable sum

abbrev Model (b : Bool) := (symmetry b).Model

end CatLib.RankFive.RepS4
