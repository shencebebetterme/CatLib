/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:34:55 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Deligne

/-! # Directed families of exterior products

Restrict a bilinear right exact functor to a directed cover of the factors
and target by abelian full subcategories. These restrictions are the local
bifunctors in the gluing proof of EGNO 1.11.2.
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

/-- The additional properties making the inherited preadditive category abelian. -/
structure StageAbelian (Q : ObjectProperty C) : Prop where
  normalMono : IsNormalMonoCategory Q.FullSubcategory
  normalEpi : IsNormalEpiCategory Q.FullSubcategory
  products : HasFiniteProducts Q.FullSubcategory
  kernels : HasKernels Q.FullSubcategory
  cokernels : HasCokernels Q.FullSubcategory

theorem StageAbelian.ofAbelian (Q : ObjectProperty C) (a : Abelian Q.FullSubcategory)
    (h : a.toPreadditive = Preadditive.fullSubcategory Q) : StageAbelian Q := by
  cases a with
  | @mk p m e b k c =>
    change p = _ at h
    subst p
    exact ⟨m,e,b,k,c⟩

@[instance_reducible] def StageAbelian.abelian {Q : ObjectProperty C} (a : StageAbelian Q) :
    Abelian Q.FullSubcategory where
  toPreadditive := Preadditive.fullSubcategory _
  toIsNormalMonoCategory := a.normalMono
  toIsNormalEpiCategory := a.normalEpi
  has_finite_products := a.products
  has_kernels := a.kernels
  has_cokernels := a.cokernels

/-- A compatible directed exhaustion of the categories in an exterior product. -/
structure DeligneStages (T : RightExactBilinearFunctor k C D P)
    (I : Type*) [SemilatticeSup I] [OrderBot I] where
  left : I → ObjectProperty C
  right : I → ObjectProperty D
  prod : I → ObjectProperty P
  left_mono : Monotone left
  right_mono : Monotone right
  prod_mono : Monotone prod
  left_cover : ∀ X, ∃ i, left i X
  right_cover : ∀ X, ∃ i, right i X
  prod_cover : ∀ X, ∃ i, prod i X
  left_abelian : ∀ i, StageAbelian (left i)
  right_abelian : ∀ i, StageAbelian (right i)
  prod_abelian : ∀ i, StageAbelian (prod i)
  left_preserves : ∀ i, PreservesFiniteColimits (left i).ι
  right_preserves : ∀ i, PreservesFiniteColimits (right i).ι
  prod_preserves : ∀ i, PreservesFiniteColimits (prod i).ι
  closed : ∀ i X Y, left i X → right i Y → prod i (T.obj.obj (X,Y))

attribute [instance] DeligneStages.left_preserves DeligneStages.right_preserves
  DeligneStages.prod_preserves

namespace DeligneStages
variable {T : RightExactBilinearFunctor k C D P} (U : DeligneStages T I)

instance abelianLeft (i : I) : Abelian (U.left i).FullSubcategory := (U.left_abelian i).abelian
instance abelianRight (i : I) : Abelian (U.right i).FullSubcategory := (U.right_abelian i).abelian
instance abelianProd (i : I) : Abelian (U.prod i).FullSubcategory := (U.prod_abelian i).abelian

variable {E : Type u} [Category.{v} E] [Abelian E] [Linear k E]

/-- Restrict a bifunctor to one pair of full subcategories. -/
def restrictPair (i : I) (F : RightExactBilinearFunctor k C D E) :
    RightExactBilinearFunctor k (U.left i).FullSubcategory (U.right i).FullSubcategory E :=
  ⟨(U.left i).ι.prod (U.right i).ι ⋙ F.obj,
    fun Y => rightExactLinear_comp k E (F := (U.left i).ι) (G := Prod.sectL C Y.obj ⋙ F.obj)
      ⟨U.left_preserves _, inferInstance⟩ (F.property.1 Y.obj),
    fun X => rightExactLinear_comp k E (F := (U.right i).ι) (G := Prod.sectR X.obj D ⋙ F.obj)
      ⟨U.right_preserves _, inferInstance⟩ (F.property.2 X.obj)⟩

/-- The restricted bifunctor at one stage of the directed family. -/
def tensor (i : I) : RightExactBilinearFunctor k (U.left i).FullSubcategory
    (U.right i).FullSubcategory (U.prod i).FullSubcategory := by
  let F := U.restrictPair i T
  let H := (U.prod i).lift F.obj (fun Z => U.closed i _ _ Z.1.property Z.2.property)
  refine ⟨H, ?_, ?_⟩
  · intro Y
    let G := Prod.sectL _ Y ⋙ H
    have : PreservesFiniteColimits (G ⋙ (U.prod i).ι) := (F.property.1 Y).1
    have : (G ⋙ (U.prod i).ι).Linear k := (F.property.1 Y).2
    refine ⟨preservesFiniteColimits_of_reflects_of_preserves G (U.prod i).ι, ?_⟩
    constructor
    intro X X' f r
    apply (U.prod i).ι.map_injective
    exact (G ⋙ (U.prod i).ι).map_smul r f
  · intro X
    let G := Prod.sectR X _ ⋙ H
    have : PreservesFiniteColimits (G ⋙ (U.prod i).ι) := (F.property.2 X).1
    have : (G ⋙ (U.prod i).ι).Linear k := (F.property.2 X).2
    refine ⟨preservesFiniteColimits_of_reflects_of_preserves G (U.prod i).ι, ?_⟩
    constructor
    intro Y Y' f r
    apply (U.prod i).ι.map_injective
    exact (G ⋙ (U.prod i).ι).map_smul r f

/-- Restrict a right exact linear functor on the product category. -/
def restrict (i : I) (G : RightExactLinearFunctor k P E) :
    RightExactLinearFunctor k (U.prod i).FullSubcategory E :=
  ⟨(U.prod i).ι ⋙ G.obj, rightExactLinear_comp k E (F := (U.prod i).ι) (G := G.obj)
    ⟨U.prod_preserves _, inferInstance⟩ G.property⟩

end DeligneStages
end CatLib
