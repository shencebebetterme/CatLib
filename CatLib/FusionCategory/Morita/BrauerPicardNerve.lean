/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:20:29 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Vertex
public import CatLib.FusionCategory.Morita.BrauerPicardUnit
public import CatLib.FusionCategory.Morita.BrauerPicardPentagon
public import CatLib.AlgebraicTopology.Realization.Based

@[expose] public section

/-!
# The nerve of the Brauer–Picard group

Edges are invertible bimodules. A triangle retains the actual balanced
product and a tetrahedron its reassociation. Forgetting those choices
would discard the third homotopy group.
-/

noncomputable section

namespace CatLib.BrauerPicard

open CategoryTheory MonoidalCategory Simplicial Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400
set_option synthInstance.maxSize 4096

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

/-- The categorical group with its representatives in bimodule categories. -/
def products : CategoricalGroup.Products (BrauerPicard k C) kˣ where
  group := isCategoricalGroup k C
  Pairing := Pairing
  hom := ofProduct
  onto := ofProduct_surjective
  Cell := Cell
  square := nonempty_cell_iff
  act z x := z • x
  act_mul := mul_smul
  act_one := one_smul _
  act_transitive x y := Cell.existsUnique_smul x y

variable {k C} in
/-- Evaluate compositional and coherence data as balanced functors. -/
def diagram {ι : Type} [LinearOrder ι]
    (x : CategoricalGroup.PreSimplex (products k C) ι) : PreSimplex k C ι where
  edge := x.edge
  triangle := x.triangle
  tetrahedron := x.tetrahedron

/-- The obstruction scalar for five objects agrees with the pentagon
ratio for the fourfold relative tensor product. -/
def pentagon : CategoricalGroup.Pentagon (products k C) where
  defect x := (diagram x).defect
  pullback {_ _} _ _ x f {_ _ _ _ _} p q r s :=
    (diagram (x.pullback f)).defect_eq (p := p) (q := q) (r := r) (s := s)
      ((diagram x).pentagonAt_defect (f.monotone p) (f.monotone q) (f.monotone r) (f.monotone s))
  cocycle x := (diagram x).defect_cocycle
  rescale {_} _ x β {_ _ _ _ _} p q r s := (diagram x).defect_rescale β p q r s

/-- The Kan complex of invertible bimodule categories. -/
abbrev nerve : SSet.{u+2} := (pentagon k C).nerve

theorem kanComplex : SSet.KanComplex (nerve k C) := (pentagon k C).kanComplex

/-- The regular bimodule with its usual tensor product. -/
def vertex : (nerve k C).obj (op ⦋0⦌) :=
  (pentagon k C).vertex (leftAction (regular k C)) (ofProduct_leftAction _)

/-- The classifying space pointed by the regular bimodule. -/
def space : PointedTopCat.{u+2} := SSet.pointedRealization (X := nerve k C) (vertex k C)

theorem pathConnected : PathConnectedSpace (space k C).right :=
  (pentagon k C).pathConnected (vertex k C)

end CatLib.BrauerPicard
