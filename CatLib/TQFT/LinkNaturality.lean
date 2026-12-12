module

public import CatLib.TQFT.FreeRibbon
public import CatLib.TQFT.LinkInvariant

/-!
# Naturality of closed ribbon diagrams

Changing the target by a strong braided functor preserving the twist
transports the RT value by the functor's unit isomorphism. The proof
applies the universal property to the empty coupon signature, so no
compatibility conditions on morphism generators remain.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
namespace CatLib.TQFT.LinkDiagram
open RibbonTangle
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]
    (r : RibbonStructure C) (s : RibbonStructure D)
    (H : C ⥤ D) [H.Braided] (h : ∀ X, H.map (r.θ.hom.app X) = s.θ.hom.app (H.obj X))
    (V : ι → C) (W : ι → D) (u : ∀ a : ι, W a ≅ H.obj (V a))

include h u in
/-- For a ribbon functor `H` and isomorphic colors `W a ≅ H(V a)` the
evaluations satisfy `ε_H ≫ H(RT_V(L)) = RT_W(L) ≫ ε_H`. -/
theorem value_natural (L : LinkDiagram ι) :
    ε H ≫ H.map (value V r L).asHom = (value W s L).asHom ≫ ε H := by
  let E := evaluate V r (noCoupons V)
  have hE (X : RibbonTangle (NoCoupons ι)) :
      (E ⋙ H).map ((Ribbons.ribbon FramedMove).θ.hom.app X) =
        s.θ.hom.app ((E ⋙ H).obj X) := by
    rw [CategoryTheory.Functor.comp_map, evaluate_twist]
    exact h _
  obtain ⟨e, ⟨he, _⟩, _⟩ := universal s W (noCoupons W) (E ⋙ H) hE u (fun c => nomatch c)
  have hε := he.unit
  change 𝟙 _ ≫ e.hom.app (𝟙_ (RibbonTangle (NoCoupons ι))) = ε H ≫ H.map (𝟙 _) at hε
  rw [H.map_id, Category.id_comp, Category.comp_id] at hε
  have heL := e.hom.naturality L
  rw [hε] at heL
  exact heL.symm

/-- Every closed diagram depends only on the isomorphism classes of its colors. -/
theorem value_iso (W : ι → C) (v : ∀ a : ι, W a ≅ V a) (L : LinkDiagram ι) :
    value V r L = value W r L := by
  have hL := value_natural r r (𝟭 C) (fun _ => rfl) V W v L
  change 𝟙 _ ≫ (value V r L).asHom = (value W r L).asHom ≫ 𝟙 _ at hL
  rw [Category.id_comp, Category.comp_id] at hL
  exact End.ext hL

end CatLib.TQFT.LinkDiagram
