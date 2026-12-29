/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:26:24 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointSpherical
public import CatLib.FusionCategory.Braid.Tower.Markov

/-! # Two adjacent projections in the tensor cube

The right closure of the two-strand projector onto a summand of the same
pivotal dimension as the simple strand is the identity. Closing the last
strand then computes the overlap of the adjacent projectors. The calculation
uses no crossing and no choice of orthogonal splitting.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter BraidTower
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section Projectors
variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- Projection to the selected summand of the first two factors. -/
def leftProjector (v : Retract Y (X ⊗ X)) :
    ((X ⊗ X) ⊗ X) ⟶ ((X ⊗ X) ⊗ X) :=
  (v.r ≫ v.i) ▷ X

/-- Projection to the same summand on the last two factors. -/
def rightProjector (v : Retract Y (X ⊗ X)) :
    ((X ⊗ X) ⊗ X) ⟶ ((X ⊗ X) ⊗ X) :=
  last X (v.r ≫ v.i)

/-- The projector of a copy of the tensor unit in the tensor cube. -/
def unitProjector (u : Retract (𝟙_ C) ((X ⊗ X) ⊗ X)) :
    ((X ⊗ X) ⊗ X) ⟶ ((X ⊗ X) ⊗ X) :=
  u.r ≫ u.i

def leftRetract (v : Retract Y (X ⊗ X)) : Retract (Y ⊗ X) ((X ⊗ X) ⊗ X) :=
  v.map (tensorRight X)

def rightRetract (v : Retract Y (X ⊗ X)) : Retract (X ⊗ Y) ((X ⊗ X) ⊗ X) :=
  (v.map (tensorLeft X)).trans (Retract.ofIso (α_ X X X).symm)

theorem leftProjector_eq (v : Retract Y (X ⊗ X)) :
    leftProjector v = (leftRetract v).r ≫ (leftRetract v).i := by
  rw [leftProjector,comp_whiskerRight]
  rfl

theorem rightProjector_eq (v : Retract Y (X ⊗ X)) :
    rightProjector v = (rightRetract v).r ≫ (rightRetract v).i := by
  change _ = ((α_ X X X).hom ≫ X ◁ v.r) ≫ X ◁ v.i ≫ (α_ X X X).inv
  rw [rightProjector,last,whiskerLeft_comp,Category.assoc,Category.assoc]

end Projectors

section Trace
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (p : PivotalStructure C)
  {X Y : C}

/-- The scalar trace of the product equals the dimension of one strand. -/
theorem adjacent_trace [Simple X] (v : Retract Y (X ⊗ X))
    (d : pivotalDimension ℂ p Y = pivotalDimension ℂ p X) :
    pivotalScalarTrace ℂ p _ (leftProjector v ≫ rightProjector v) =
      pivotalDimension ℂ p X := by
  have e : pivotalScalarTrace ℂ p _ (v.r ≫ v.i) = 1 * pivotalDimension ℂ p X := by
    rw [pivotalScalarTrace_retract,d,one_mul]
  rw [pivotalScalarTrace_cyclic,rightProjector,leftProjector,markov ℂ p e,
    one_mul,pivotalScalarTrace_retract,d]

end Trace
end CatLib.AdjointThreeFour
