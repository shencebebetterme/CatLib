module

public import CatLib.TQFT.ColorComparison
public import CatLib.TQFT.RibbonGeneration

/-!
# The universal property of the presented ribbon category

The images of upward colors and original coupons are free parameters.
A family of isomorphisms on these colors induces a comparison on every
typed tensor word. Its only remaining compatibility test is naturality
at the original coupons. With no coupons this condition is vacuous.

This is the algebraic universal property for the local presentation.
See Shum, *Tortile tensor categories*, and Reshetikhin–Turaev,
*Ribbon graphs and their invariants derived from quantum groups*.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT.RibbonTangle
open Presented
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {Q : Word ι → Word ι → Type*}
    {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (r : RibbonStructure C)

/-- The generating object of color `a` with the positive orientation. -/
abbrev strand (Q : Word ι → Word ι → Type*) (a : ι) : RibbonTangle Q := ⟨.of (.up a)⟩

section Compare
variable {F G : RibbonTangle Q ⥤ C} [F.Braided] [G.Braided]
    (hF : ∀ X, F.map ((Ribbons.ribbon FramedMove).θ.hom.app X) = r.θ.hom.app (F.obj X))
    (hG : ∀ X, G.map ((Ribbons.ribbon FramedMove).θ.hom.app X) = r.θ.hom.app (G.obj X))
    (u : ∀ a : ι, F.obj (strand Q a) ≅ G.obj (strand Q a))
    (q : ∀ {X Y} (c : Q X Y), (compareColors F G u).Commutes (RibbonDiagram.coupon c))

include hF hG q in
/-- A compatible isomorphism on colors extends uniquely to a monoidal
natural isomorphism `F ≅ G`. No data on duals, bends or tensors are inputs. -/
theorem compare_unique :
    ∃! i : F ≅ G, i.hom.IsMonoidal ∧ ∀ a : ι, i.hom.app (strand Q a) = (u a).hom := by
  let e := liftComparison (compareColors F G u) r hF hG (compareColors_cap F G u)
  have w : ∀ a : ι, e.wordIso.hom.app (.of (.up a)) = (u a).hom :=
    compareColors_up F G u
  obtain ⟨i, ⟨hi, h⟩, uniq⟩ := Ribbons.comparison_unique_on_colors e r hF hG q
  refine ⟨i, ⟨hi, fun a => (h a).trans (w a)⟩, ?_⟩
  rintro j ⟨hj, h'⟩
  exact uniq j ⟨hj, fun a => (h' a).trans (w a).symm⟩

end Compare

variable (V : ι → C) (a : Planar.Assignment V Q)

/-- The evaluation on the given colors and coupon maps is a ribbon functor
extending the assignment. In particular `RT(up i) = V i` definitionally. -/
theorem evaluate_spec :
    (∀ X, (evaluate V r a).map ((Ribbons.ribbon FramedMove).θ.hom.app X) =
      r.θ.hom.app ((evaluate V r a).obj X)) ∧
    (∀ i, (evaluate V r a).obj (strand Q i) = V i) ∧
    (∀ {X Y} (c : Q X Y), (evaluate V r a).map (ofDiagram (RibbonDiagram.coupon c)) = a c) :=
  ⟨evaluate_twist V r a, fun _ => rfl, fun c => evaluate_coupon V r a c⟩

/-- Universal property for a typed signature. To compare `RT(V,a)` with a
braided twist-preserving `G`, supply only the isomorphisms on the colors
and the commuting squares at the original generators. -/
theorem universal (G : RibbonTangle Q ⥤ C) [G.Braided]
    (hG : ∀ X, G.map ((Ribbons.ribbon FramedMove).θ.hom.app X) = r.θ.hom.app (G.obj X))
    (u : ∀ i : ι, V i ≅ G.obj (strand Q i))
    (q : ∀ {X Y} (c : Q X Y),
      a c ≫ (compareColors (evaluate V r a) G u).wordIso.hom.app Y =
        (compareColors (evaluate V r a) G u).wordIso.hom.app X ≫
          G.map (ofDiagram (RibbonDiagram.coupon c))) :
    ∃! e : evaluate V r a ≅ G, e.hom.IsMonoidal ∧
      ∀ i : ι, e.hom.app (strand Q i) = (u i).hom :=
  compare_unique r (evaluate_twist V r a) hG u (fun c => q c)

end CatLib.TQFT.RibbonTangle
