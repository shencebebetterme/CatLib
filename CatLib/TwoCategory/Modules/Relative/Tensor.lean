/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:47:00 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.TensorBase
public import CatLib.TwoCategory.Modules.Relative.Map
public import CatLib.TwoCategory.Modules.Relative.Outer
public import CatLib.TwoCategory.Modules.Relative.Compositor

/-! # The relative tensor pseudofunctor of finite semisimple bimodule categories

Each choice of bimodule models gives a pseudofunctor out of the
cartesian product of the two bicategories. Its comparison isomorphisms
are equivariant by descent. Faithfulness of the underlying functor
on 2-cells reduces the five coherence equations to those on balanced
products. Tensoring is additive and linear on each hom variable.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory Bicategory RelativeDeligneTensorProduct
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
universe u v

section Arbitrary
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

variable {M M' : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N N' : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P P' : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)

instance tensorHom_additive_first (G : N ⟶ N') :
    (CategoryTheory.Prod.sectL (M ⟶ M') G ⋙ tensorHom T S).Additive where
  map_add {_ _ s t} := hom_ext (tensorUnderlying_add_left T S s t G)

instance tensorHom_linear_first (G : N ⟶ N') :
    (CategoryTheory.Prod.sectL (M ⟶ M') G ⋙ tensorHom T S).Linear k where
  map_smul s r := hom_ext (tensorUnderlying_smul_left T S s G r)

instance tensorHom_additive_second (F : M ⟶ M') :
    (CategoryTheory.Prod.sectR F (N ⟶ N') ⋙ tensorHom T S).Additive where
  map_add {_ _ s t} := hom_ext (tensorUnderlying_add_right T S s t F)

instance tensorHom_linear_second (F : M ⟶ M') :
    (CategoryTheory.Prod.sectR F (N ⟶ N') ⋙ tensorHom T S).Linear k where
  map_smul s r := hom_ext (tensorUnderlying_smul_right T S s F r)

variable (product : FiniteSemisimpleBimoduleCategory.{u,v} k C D →
      FiniteSemisimpleBimoduleCategory.{u,v} k D E →
      FiniteSemisimpleBimoduleCategory.{u,v} k C E)
    (model : ∀ (M : FiniteSemisimpleBimoduleCategory.{u,v} k C D)
        (N : FiniteSemisimpleBimoduleCategory.{u,v} k D E),
      BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier (product M N).carrier)

local notation "A" X:max => model (X).1 (X).2
local notation "U" X:max => BimoduleTensorProduct.toRelativeDeligneTensorProduct (A X)
local notation "p" F:max => middlePair (F).1 (F).2
local notation "q" s:max => middleMap (s).1 (s).2

/-- With any choice of relative products, tensoring bimodule categories,
functors and transformations is pseudofunctorial. -/
def tensorFunctorOf : FiniteSemisimpleBimoduleCategory.{u,v} k C D ×
    FiniteSemisimpleBimoduleCategory.{u,v} k D E ⥤ᵖ
    FiniteSemisimpleBimoduleCategory.{u,v} k C E where
  obj X := product X.1 X.2
  map {X Y} F := tensorMap (A X) (A Y) F.1 F.2
  map₂ {X Y} {_ _} s := tensorMap₂ (A X) (A Y) s.1 s.2
  map₂_id {X Y} F := (tensorHom (A X) (A Y)).map_id (F.1,F.2)
  map₂_comp {X Y} {_ _ _} s t :=
    (tensorHom (A X) (A Y)).map_comp (s.1 ×ₘ s.2) (t.1 ×ₘ t.2)
  mapId X := tensorId (A X)
  mapComp {X Y Z} F G := (tensorComp (A X) (A Y) (A Z) F.1 F.2 G.1 G.2).symm
  map₂_whisker_left {X Y Z} F _ _ s :=
    hom_ext ((U X).pairProduct_whisker_left (U Y) (U Z) (p F) (q s))
  map₂_whisker_right {X Y Z} {_ _} s G :=
    hom_ext ((U X).pairProduct_whisker_right (U Y) (U Z) (q s) (p G))
  map₂_associator {X Y Z W} F G H :=
    hom_ext ((U X).pairProduct_associator (U Y) (U Z) (U W) (p F) (p G) (p H))
  map₂_left_unitor {X Y} F := hom_ext ((U X).pairProduct_left_unitor (U Y) (p F))
  map₂_right_unitor {X Y} F := hom_ext ((U X).pairProduct_right_unitor (U Y) (p F))

end Arbitrary

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C D E : Type (u+1)) [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

/-- The relative Deligne product over `D` with its outer actions is
a pseudofunctor in the two finite semisimple bimodule categories. -/
def relativeTensorFunctor : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D ×
    FiniteSemisimpleBimoduleCategory.{u+1,u} k D E ⥤ᵖ
    FiniteSemisimpleBimoduleCategory.{u+1,u} k C E :=
  tensorFunctorOf relativeProduct relativeTensor

@[simp] theorem relativeTensorFunctor_obj (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E) :
    (relativeTensorFunctor k C D E).obj (M,N) = M.relativeProduct N := rfl

variable {k C D E} {M M' : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N N' : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}

@[simp] theorem relativeTensorFunctor_map (F : M ⟶ M') (G : N ⟶ N') :
    (relativeTensorFunctor k C D E).map (F ×ₘ G) =
      tensorMap (M.relativeTensor N) (M'.relativeTensor N') F G := rfl

@[simp] theorem relativeTensorFunctor_map₂ {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    (s : F ⟶ F') (t : G ⟶ G') :
    (relativeTensorFunctor k C D E).map₂ (a := (M,N)) (b := (M',N'))
      (f := F ×ₘ G) (g := F' ×ₘ G') (s ×ₘ t) =
      tensorMap₂ (M.relativeTensor N) (M'.relativeTensor N') s t := rfl

/-- Left tensoring by a fixed bimodule. -/
def relativeTensorLeft (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (E : Type (u+1)) [Category.{u} E] [FusionCategory k E] :
    FiniteSemisimpleBimoduleCategory.{u+1,u} k D E ⥤ᵖ
      FiniteSemisimpleBimoduleCategory.{u+1,u} k C E :=
  (Bicategory.Prod.sectR M _).toPseudofunctor.comp (relativeTensorFunctor k C D E)

/-- Right tensoring by a fixed bimodule. -/
def relativeTensorRight (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C] :
    FiniteSemisimpleBimoduleCategory.{u+1,u} k C D ⥤ᵖ
      FiniteSemisimpleBimoduleCategory.{u+1,u} k C E :=
  (Bicategory.Prod.sectL _ N).toPseudofunctor.comp (relativeTensorFunctor k C D E)

instance relativeTensorLeft_additive (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (N N' : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E) :
    ((M.relativeTensorLeft E).mapFunctor N N').Additive :=
  tensorHom_additive_second (M.relativeTensor N) (M.relativeTensor N') (𝟙 M)

instance relativeTensorLeft_linear (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (N N' : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E) :
    ((M.relativeTensorLeft E).mapFunctor N N').Linear k :=
  tensorHom_linear_second (M.relativeTensor N) (M.relativeTensor N') (𝟙 M)

instance relativeTensorRight_additive (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)
    (M M' : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D) :
    ((N.relativeTensorRight C).mapFunctor M M').Additive :=
  tensorHom_additive_first (M.relativeTensor N) (M'.relativeTensor N) (𝟙 N)

instance relativeTensorRight_linear (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)
    (M M' : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D) :
    ((N.relativeTensorRight C).mapFunctor M M').Linear k :=
  tensorHom_linear_first (M.relativeTensor N) (M'.relativeTensor N) (𝟙 N)

end CatLib.FiniteSemisimpleBimoduleCategory
