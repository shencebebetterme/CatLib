/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:40:17 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneStageMorphisms
public import CatLib.CategoryTheory.Abelian.DirectedGluing

/-! # The compatible local lifts of a right exact bifunctor

Choose an extension at every stage. Comparing extensions on exterior
products determines transition isomorphisms. Local full faithfulness
proves the cocycle identity.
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

variable (F : RightExactBilinearFunctor k C D E)

local notation "R" => deligneRestriction k E
include h

def stageLift (i : I) : RightExactLinearFunctor k (U.prod i).FullSubcategory E := by
  have := h i
  exact (R (U.tensor i)).objPreimage (U.restrictPair i F)

def stageIso (i : I) :
    (U.tensor i).obj ⋙ (U.stageLift h F i).obj ≅ (U.restrictPair i F).obj := by
  have := h i
  exact (rightExactBilinear k _ _ E).ι.mapIso
    ((R (U.tensor i)).objObjPreimageIso (U.restrictPair i F))

variable {i j l : I}

def compareProducts (r : i ≤ j) :
    (R (U.tensor i)).obj (U.stageLift h F i) ≅
      (R (U.tensor i)).obj (U.restrictAlong r (U.stageLift h F j)) :=
  ObjectProperty.isoMk _ ((U.stageIso h F i) ≪≫
    (Functor.isoWhiskerLeft (U.inclusionPair r) (U.stageIso h F j)).symm)

def transition (r : i ≤ j) : (U.stageLift h F i).obj ≅
    U.inclusion r ⋙ (U.stageLift h F j).obj := by
  have := h i
  exact (rightExactLinear k _ E).ι.mapIso
    ((R (U.tensor i)).preimageIso (U.compareProducts h F r))

/-- Transition isomorphisms give back the prescribed comparison on products. -/
theorem transition_app (r : i ≤ j) (Z : (U.left i).FullSubcategory × (U.right i).FullSubcategory) :
    (U.transition h F r).hom.app ((U.tensor i).obj.obj Z) ≫
      (U.stageIso h F j).hom.app ((U.inclusionPair r).obj Z) =
    (U.stageIso h F i).hom.app Z := by
  have := h i
  let a := U.compareProducts h F r
  have eq := congrArg (fun f => f.hom.app Z) ((R (U.tensor i)).map_preimage a.hom)
  change (U.transition h F r).hom.app ((U.tensor i).obj.obj Z) =
    (U.stageIso h F i).hom.app Z ≫ (U.stageIso h F j).inv.app ((U.inclusionPair r).obj Z) at eq
  rw [eq, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

theorem transition_comp (r : i ≤ j) (s : j ≤ l) :
    (U.transition h F r).hom ≫ Functor.whiskerLeft (U.inclusion r) (U.transition h F s).hom =
      (U.transition h F (r.trans s)).hom := by
  refine U.stage_ext h i (U.stageLift h F i)
    (U.restrictAlong (r.trans s) (U.stageLift h F l)) _ _ (fun Z => ?_)
  apply (cancel_mono ((U.stageIso h F l).hom.app ((U.inclusionPair (r.trans s)).obj Z))).mp
  rw [NatTrans.comp_app, Category.assoc, U.transition_app]
  let W := (U.inclusionPair r).obj Z
  change _ ≫ (U.transition h F s).hom.app ((U.tensor j).obj.obj W) ≫
    (U.stageIso h F l).hom.app ((U.inclusionPair s).obj W) = _
  rw [U.transition_app h F s W]
  exact U.transition_app h F r Z

/-- The local extensions form descent data on the product category. -/
def glueData : DirectedGluing U.prod E where
  mono := U.prod_mono
  cover := U.prod_cover
  F i := (U.stageLift h F i).obj
  step r X := (U.transition h F r).app X
  natural := fun {_ _} r {_ _} f => (U.transition h F r).hom.naturality f
  cocycle r s X := congrArg (fun a => a.app X) (U.transition_comp h F r s)

/-- Linearity and right exactness are detected on finite diagrams. -/
theorem glue_rightExact : rightExactLinear k P E (U.glueData h F).glue := by
  let G := (U.glueData h F).glue
  have loc (i : I) : rightExactLinear k _ E ((U.prod i).ι ⋙ G) := by
    let L := U.stageLift h F i
    have : PreservesFiniteColimits L.obj := L.property.1
    have : L.obj.Linear k := L.property.2
    let e : L.obj ≅ (U.prod i).ι ⋙ G := ((U.glueData h F).comparison i).symm
    exact ⟨preservesFiniteColimits_of_natIso e, Functor.linear_of_iso k e⟩
  constructor
  · change PreservesFiniteColimits G
    constructor
    intro J _ _
    constructor
    intro K
    choose t ht using fun j => U.prod_cover (K.obj j)
    let i := Finset.univ.sup t
    let H := (U.prod i).lift K (fun j => U.prod_mono
      (show t j ≤ i from Finset.le_sup (f := t) (Finset.mem_univ j)) _ (ht j))
    have : PreservesFiniteColimits ((U.prod i).ι ⋙ G) := (loc i).1
    exact preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves (U.prod i).ι (colimit.isColimit H))
      (isColimitOfPreserves ((U.prod i).ι ⋙ G) (colimit.isColimit H))
  · constructor
    intro X Y f r
    obtain ⟨i,x⟩ := U.prod_cover X
    obtain ⟨j,y⟩ := U.prod_cover Y
    let X' : (U.prod (i ⊔ j)).FullSubcategory := ⟨X,U.prod_mono le_sup_left _ x⟩
    let Y' : (U.prod (i ⊔ j)).FullSubcategory := ⟨Y,U.prod_mono le_sup_right _ y⟩
    have : ((U.prod (i ⊔ j)).ι ⋙ G).Linear k := (loc (i ⊔ j)).2
    exact ((U.prod (i ⊔ j)).ι ⋙ G).map_smul r (ObjectProperty.homMk f : X' ⟶ Y')

end DeligneStages
end CatLib
