/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:48:21 +08:00
-/
module

public import CatLib.Topology.LensSpace.Monodromy
public import CatLib.Topology.LensSpace.Product
public import CatLib.Topology.LensSpace.Sphere
public import CatLib.FusionCategory.LensSpace.StateSum

/-! # Contraction from the attaching map of the surgery spine

Index the sheets at the base point by the lifts of the positive circuit
of the core. Moving the cut one place bends the final strand to the front.
The return of the zeroth lift determines how far the cut moves.
-/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (p : PivotalStructure C) (V : C) (n : ℕ)

def moveCut (f : 𝟙_ C ⟶ sheets V n) : 𝟙_ C ⟶ sheets V n :=
  rotateLastForm p (f ≫ (lastCut V n).hom) ≫ (firstCut V n).hom

def shiftedEdge (s : ℕ) (R : Resolution (sheets V n)) : ℂ :=
  (TensorCategory.unitEndEquiv C ℂ).symm
    (End.of (∑ j, (moveCut p V n)^[s] (R.incoming j) ≫ R.outgoing j))

theorem shiftedEdge_one (R : Resolution (sheets V n)) :
    shiftedEdge p V n 1 R = edge p V n R := by
  simp only [shiftedEdge,Function.iterate_one,moveCut,Category.assoc,edge,link]

variable [Fintype (SimpleClass C)]

def contraction (m s : ℕ) : ℂ :=
  (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep *
    shiftedEdge p i.rep (m+1) s (resolve (sheets i.rep (m+1)))) / volume p

/-- Use the standard sphere and product skeleta under the homeomorphisms
`Geometry.one` and `Geometry.zero`. In the other framings read off the
number of sheets and the rotation from the attaching map. -/
def geometricSum : ℕ → ℂ
  | 0 => product p
  | 1 => sphere p
  | m+2 => contraction p (Geometry.valence (m+2) 0 - 2) (Geometry.shift (m+2))

theorem geometricSum_eq (j : ℕ) : geometricSum p j = stateSum p j := by
  match j with
  | 0 | 1 => rfl
  | m+2 =>
    rw [geometricSum,Geometry.valence_eq,Geometry.shift_eq,Nat.add_sub_cancel]
    simp only [contraction,shiftedEdge_one,stateSum,disk]

variable [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
    [Fintype (SimpleClass (Center C))] (r : RibbonStructure (Center C))

theorem geometric_surgery (hs : p.IsSpherical) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (j : ℕ) : geometricSum p j = numerator r j / volume p ^ 2 :=
  (geometricSum_eq p j).trans (surgery p r hs ht j)

end CatLib.LensSpace
