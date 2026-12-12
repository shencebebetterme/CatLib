module

public import CatLib.TQFT.BoundaryLift
public import CatLib.TQFT.CapGeneration
public import CatLib.TQFT.RibbonComparison

/-!
# Determination of ribbon diagrams by upward caps

A monoidal comparison on wires between braided, twist-preserving functors
intertwines all crossings and twists. In the ribbon presentation, reversed
caps and tensor caps can therefore be recovered from the upward caps.
Then duality determines the cups.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT.RibbonTangle
open Presented RibbonDiagram
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {Q : Word ι → Word ι → Type*}
    {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    {F G : RibbonTangle Q ⥤ C} [F.Braided] [G.Braided]
    (e : WireComparison F G) (r : RibbonStructure C)
    (hF : ∀ X, F.map ((Ribbons.ribbon FramedMove).θ.hom.app X) = r.θ.hom.app (F.obj X))
    (hG : ∀ X, G.map ((Ribbons.ribbon FramedMove).θ.hom.app X) = r.θ.hom.app (G.obj X))
    (hcap : ∀ a : ι, e.Commutes (.cap (.of (.up a))))

include hF hG hcap in
/-- Naturality on the positive generator caps forces it for every `cap X`. -/
theorem commutes_cap (X : Word ι) : e.Commutes (.cap X) := by
  refine cap_induction (Q := Q) (fun f => e.Commutes f) (fun u => e.wordIso.hom.naturality u)
    ?_ (Ribbons.commutes_over e) hcap (fun a b => e.seq a b)
    (fun a b => e.parallel a b) (fun a b => e.of_eq a b) X
  intro W m
  apply Ribbons.commutes_twist e W _ m
  let A : RibbonTangle Q := ⟨W⟩
  change F.map ((Ribbons.ribbon FramedMove).θ.hom.app A) ≫ _ =
    _ ≫ G.map ((Ribbons.ribbon FramedMove).θ.hom.app A)
  rw [hF, hG]
  exact (r.θ.hom.naturality (e.wordIso.hom.app W)).symm

/-- The coherent comparison including all bends is obtained from the
positive generator caps, via `cap X` and its uniquely paired cup. -/
def liftComparison : BoundaryComparison F G where
  toWireComparison := e
  cap X := commutes_cap e r hF hG hcap X
  cup X := e.cup_of_cap X (commutes_cap e r hF hG hcap X)

end CatLib.TQFT.RibbonTangle
