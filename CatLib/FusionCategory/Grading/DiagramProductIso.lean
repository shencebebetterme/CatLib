/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:09:33 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DiagramExtension
public import CatLib.FusionCategory.Grading.ProductAssociators
public import CatLib.FusionCategory.Morita.BrauerPicardDiagramChange

@[expose] public section

/-! # Product tensorators as comparisons of Brauer–Picard diagrams -/

noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BrauerPicard CategoricalGroup
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
  {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

open PicardMultiplication BrauerPicard.RegularDiagram
namespace PicardMultiplication.ProductIso

variable {P Q : PicardMultiplication k G B}

/-- Compare every multiplication in the diagram. The target degrees
are transported by the same equality used for the two products. -/
def diagramComparison (j : P.ProductIso Q) (a : P.CoherentReassociation)
    (b : Q.CoherentReassociation) :
    BrauerPicard.Comparison a.diagram.toDiagramFrame b.diagram where
  J f := j.J (degree f)
  change p := j.changeTo (degree_comp p)

variable (a : P.CoherentReassociation) (b : Q.CoherentReassociation)

/-- Reading a comparison on the standard edges and triangles. -/
def ofDiagram (z : BrauerPicard.Comparison a.diagram.toDiagramFrame b.diagram) : P.ProductIso Q where
  J g := z.J (edge g)
  i g h := (z.change (edge_mul (rfl : g*h = _))).i
  linear g h := (z.change (edge_mul (rfl : g*h = _))).linear

theorem diagramComparison_surjective :
    Function.Surjective (fun j : P.ProductIso Q => j.diagramComparison a b) := by
  rintro ⟨J₀, change⟩
  refine ⟨ofDiagram a b ⟨J₀,change⟩, ?_⟩
  dsimp only [ofDiagram, diagramComparison]
  congr 1
  funext i j l f g h p
  subst h
  rfl

variable (j : P.ProductIso Q)

/-- The same change of the four products is used by the diagram pullback
and by the tensorator on the orthogonal sum. -/
theorem diagramComparison_pull :
    (j.diagramComparison a b).pull = (j.pullCoherent b).diagram := by
  refine CategoricalGroup.Pentagon.Diagram.ext' (fun _ => rfl) (fun _ => HEq.rfl) ?_
  intro i₀ i₁ i₂ i₃ f g l fg gl m p q r s
  subst fg gl
  subst s
  apply heq_of_eq
  apply Subtype.ext
  let i := degree (G := G) f
  let u := degree (G := G) g
  let v := degree (G := G) l
  refine Eq.trans ?_ ((j.pullCoherent b).property.1.reindex_standard i u v).symm
  have w := congrArg (fun t => (j.change i u).pull (j.changeTo (mul_assoc i u v)) (j.change u v)
    (j.change i (u*v)) (j.J (i*(u*v))).toEquivalence.fullyFaithfulFunctor t)
    (b.property.1.reindex_standard i u v)
  exact w

theorem pull_eq_of_intertwines (h : j.Intertwines a.val b.val) :
    (j.diagramComparison a b).pull = a.diagram := by
  rw [diagramComparison_pull]
  exact congrArg CoherentReassociation.diagram (Subtype.ext (j.pull_unique h).symm)

end PicardMultiplication.ProductIso
end CatLib
