import CatLib.TQFT.FreeRibbon
import CatLib.TQFT.LinkInvariant

/-! # Test the universal property with just the generating colors as data -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT RibbonTangle

variable {ι : Type*} {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] (r : RibbonStructure C) (V : ι → C)

example {Q : Word ι → Word ι → Type*} (a : Planar.Assignment V Q) (i : ι) :
    (evaluate V r a).obj (strand Q i) = V i := (evaluate_spec r V a).2.1 i

example (G : RibbonTangle (NoCoupons ι) ⥤ C) [G.Braided]
    (hG : ∀ X, G.map ((Ribbons.ribbon FramedMove).θ.hom.app X) = r.θ.hom.app (G.obj X))
    (u : ∀ i : ι, V i ≅ G.obj (strand (NoCoupons ι) i)) :
    ∃! e : evaluate V r (LinkDiagram.noCoupons V) ≅ G, e.hom.IsMonoidal ∧
      ∀ i : ι, e.hom.app (strand (NoCoupons ι) i) = (u i).hom :=
  universal r V (LinkDiagram.noCoupons V) G hG u (fun c => nomatch c)

#print axioms Presented.WireComparison.cap_iff
#print axioms Presented.WireComparison.cup_of_cap
#print axioms Presented.compareColors_cap
#print axioms commutes_cap
#print axioms liftComparison
#print axioms compare_unique
#print axioms evaluate_spec
#print axioms universal
