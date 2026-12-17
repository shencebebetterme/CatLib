/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:39:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneStages

/-! # Full faithfulness by restriction to a directed cover

A natural transformation prescribed on exterior products extends uniquely
at each stage. Local uniqueness makes the extensions agree on overlaps.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

universe v u
variable {k : Type*} [Field k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {I : Type*} [SemilatticeSup I] [OrderBot I]

namespace DeligneStages
variable {T : RightExactBilinearFunctor k C D P} (U : DeligneStages T I)

variable {E : Type u} [Category.{v} E] [Abelian E] [Linear k E]
    (h : ∀ i, (deligneRestriction k E (U.tensor i)).IsEquivalence)

section Local
variable {i j : I}

def inclusion (a : i ≤ j) : (U.prod i).FullSubcategory ⥤ (U.prod j).FullSubcategory :=
  ObjectProperty.ιOfLE (U.prod_mono a)

def inclusionPair (a : i ≤ j) :
    (U.left i).FullSubcategory × (U.right i).FullSubcategory ⥤
    (U.left j).FullSubcategory × (U.right j).FullSubcategory :=
  (ObjectProperty.ιOfLE (U.left_mono a)).prod (ObjectProperty.ιOfLE (U.right_mono a))

theorem inclusion_rightExact (a : i ≤ j) :
    rightExactLinear k _ _ (U.inclusion a) := by
  have : PreservesFiniteColimits (U.inclusion a ⋙ (U.prod j).ι) := U.prod_preserves i
  exact ⟨preservesFiniteColimits_of_reflects_of_preserves (U.inclusion a) (U.prod j).ι,
    ⟨fun _ _ => rfl⟩⟩

def restrictAlong (a : i ≤ j) (G : RightExactLinearFunctor k (U.prod j).FullSubcategory E) :
    RightExactLinearFunctor k (U.prod i).FullSubcategory E :=
  ⟨U.inclusion a ⋙ G.obj, rightExactLinear_comp k E (F := U.inclusion a) (G := G.obj)
    (U.inclusion_rightExact a) G.property⟩

include h in
/-- At a single stage two natural transformations agree on all objects as
soon as they agree on products. -/
theorem stage_ext (i : I) (F G : RightExactLinearFunctor k (U.prod i).FullSubcategory E)
    (a b : F.obj ⟶ G.obj)
    (eq : ∀ Z, a.app ((U.tensor i).obj.obj Z) = b.app ((U.tensor i).obj.obj Z)) : a = b := by
  have := h i
  let R := deligneRestriction k E (U.tensor i)
  have e : R.map (ObjectProperty.homMk a : F ⟶ G) = R.map (ObjectProperty.homMk b) :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext eq))
  exact congrArg InducedCategory.Hom.hom (R.map_injective e)

end Local

section Global
variable (F G : RightExactLinearFunctor k P E) (a : T.obj ⋙ F.obj ⟶ T.obj ⋙ G.obj)

include h a in
theorem exists_stage_extension (i : I) :
    ∃ b : (U.restrict i F).obj ⟶ (U.restrict i G).obj,
      ∀ Z, b.app ((U.tensor i).obj.obj Z) = a.app (Z.1.obj,Z.2.obj) := by
  have := h i
  let R := deligneRestriction k E (U.tensor i)
  let α : R.obj (U.restrict i F) ⟶ R.obj (U.restrict i G) :=
    ObjectProperty.homMk (Functor.whiskerLeft ((U.left i).ι.prod (U.right i).ι) a)
  exact ⟨(R.preimage α).hom, fun Z =>
    congrArg (fun f => f.hom.app Z) (R.map_preimage α)⟩

include h a in
/-- Glue the unique extensions of a transformation between restricted functors. -/
theorem exists_extension :
    ∃ b : F.obj ⟶ G.obj, ∀ Z, b.app (T.obj.obj Z) = a.app Z := by
  choose b hb using U.exists_stage_extension h F G a
  have comp {i j : I} (r : i ≤ j) {X : P} (x : U.prod i X) :
      (b i).app ⟨X,x⟩ = (b j).app ⟨X, U.prod_mono r _ x⟩ := by
    have eq : b i = Functor.whiskerLeft (U.inclusion r) (b j) := by
      refine U.stage_ext h i (U.restrict i F) (U.restrict i G) _ _ (fun Z => ?_)
      exact (hb i Z).trans (hb j ((U.inclusionPair r).obj Z)).symm
    exact congrArg (fun t => t.app ⟨X,x⟩) eq
  choose t ht using U.prod_cover
  let c (X : P) := (b (t X)).app ⟨X,ht X⟩
  have loc (X : P) (i : I) (x : U.prod i X) : c X = (b i).app ⟨X,x⟩ :=
    (comp (le_sup_left : t X ≤ t X ⊔ i) (ht X)).trans (comp le_sup_right x).symm
  have nat {X Y : P} (f : X ⟶ Y) : F.obj.map f ≫ c Y = c X ≫ G.obj.map f := by
    let i := t X ⊔ t Y
    have x := U.prod_mono (show t X ≤ i from le_sup_left) _ (ht X)
    have y := U.prod_mono (show t Y ≤ i from le_sup_right) _ (ht Y)
    rw [loc X i x, loc Y i y]
    exact (b i).naturality (ObjectProperty.homMk f : (⟨X,x⟩ : (U.prod i).FullSubcategory) ⟶ ⟨Y,y⟩)
  refine ⟨⟨c,fun _ _ f => nat f⟩, ?_⟩
  rintro ⟨X,Y⟩
  obtain ⟨i,x⟩ := U.left_cover X
  obtain ⟨j,y⟩ := U.right_cover Y
  let z : (U.left (i ⊔ j)).FullSubcategory × (U.right (i ⊔ j)).FullSubcategory :=
    (⟨X,U.left_mono le_sup_left _ x⟩, ⟨Y,U.right_mono le_sup_right _ y⟩)
  exact (loc _ _ ((U.tensor _).obj.obj z).property).trans (hb _ z)

end Global

include h in
theorem restriction_faithful : (deligneRestriction k E T).Faithful where
  map_injective {F G} a b he := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    obtain ⟨i,x⟩ := U.prod_cover X
    have eq := U.stage_ext h i (U.restrict i F) (U.restrict i G)
      (Functor.whiskerLeft (U.prod i).ι a.hom) (Functor.whiskerLeft (U.prod i).ι b.hom)
      (fun Z => congrArg (fun f => f.hom.app (Z.1.obj,Z.2.obj)) he)
    exact congrArg (fun t => t.app ⟨X,x⟩) eq

include h in
theorem restriction_full : (deligneRestriction k E T).Full where
  map_surjective {F G} a := by
    obtain ⟨b,hb⟩ := U.exists_extension h F G a.hom
    exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ (NatTrans.ext (funext hb))⟩

end DeligneStages
end CatLib
