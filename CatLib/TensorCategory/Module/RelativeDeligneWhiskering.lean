/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:41:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneCompositor

/-! # Pseudofunctor laws for the relative Deligne product

A composable chain of pairs of module functors induces functors
between the corresponding relative products. Their comparisons obey
the two whiskering, associator and unit axioms, by restriction to exterior
objects. The equations are oriented as in `CategoryTheory.Pseudofunctor`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 900000
universe v u

/-- A pair of module functors on opposite sides of the same acting category. -/
abbrev Pair (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
    (M N M' N' : Type u) [Category.{v} M] [Category.{v} N] [Category.{v} M'] [Category.{v} N']
    [Abelian M] [Abelian N] [Abelian M'] [Abelian N']
    [Linear k M] [Linear k N] [Linear k M'] [Linear k N']
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [MonoidalRightAction C M'] [MonoidalLeftAction C N'] :=
  RightExactModuleFunctor Cᴹᵒᵖ M M' k × RightExactModuleFunctor C N N' k

variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    {M N P M' N' Q M'' N'' R M''' N''' W : Type u}
    [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [Category.{v} M'] [Category.{v} N'] [Category.{v} Q]
    [Abelian M'] [Abelian N'] [Abelian Q] [Linear k M'] [Linear k N'] [Linear k Q]
    [MonoidalRightAction C M'] [MonoidalLeftAction C N']
    [Category.{v} M''] [Category.{v} N''] [Category.{v} R]
    [Abelian M''] [Abelian N''] [Abelian R] [Linear k M''] [Linear k N''] [Linear k R]
    [MonoidalRightAction C M''] [MonoidalLeftAction C N'']
    [Category.{v} M'''] [Category.{v} N'''] [Category.{v} W]
    [Abelian M'''] [Abelian N'''] [Abelian W] [Linear k M'''] [Linear k N'''] [Linear k W]
    [MonoidalRightAction C M'''] [MonoidalLeftAction C N''']
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (S : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M') (N := N') (P := Q) k)
    (U : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M'') (N := N'') (P := R) k)
    (V : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M''') (N := N''') (P := W) k)

local notation "D₁" => Pair k C M N M' N'
local notation "D₂" => Pair k C M' N' M'' N''
local notation "D₃" => Pair k C M'' N'' M''' N'''

/-- Componentwise diagrammatic composition. -/
abbrev pairComp (F : D₁) (G : D₂) : Pair k C M N M'' N'' :=
  ((RightExactModuleFunctor.postcompose M G.1).obj F.1,
   (RightExactModuleFunctor.postcompose N G.2).obj F.2)

abbrev pairWhiskerLeft (F : D₁) {G H : D₂} (s : G ⟶ H) : pairComp F G ⟶ pairComp F H :=
  (RightExactModuleFunctor.precompose M'' F.1).map s.1 ×ₘ
    (RightExactModuleFunctor.precompose N'' F.2).map s.2

abbrev pairWhiskerRight {F G : D₁} (s : F ⟶ G) (H : D₂) : pairComp F H ⟶ pairComp G H :=
  (RightExactModuleFunctor.postcompose M H.1).map s.1 ×ₘ
    (RightExactModuleFunctor.postcompose N H.2).map s.2

abbrev pairAssoc (F : D₁) (G : D₂) (H : D₃) :
    pairComp (pairComp F G) H ≅ pairComp F (pairComp G H) :=
  (RightExactModuleFunctor.compAssoc F.1 G.1 H.1).prod
    (RightExactModuleFunctor.compAssoc F.2 G.2 H.2)

abbrev pairId (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
    (M N : Type u) [Category.{v} M] [Category.{v} N]
    [Abelian M] [Abelian N] [Linear k M] [Linear k N]
    [MonoidalRightAction C M] [MonoidalLeftAction C N] : Pair k C M N M N :=
  (𝟙_ _, 𝟙_ _)

abbrev pairLeftUnitor (F : D₁) : pairComp (pairId k C M N) F ≅ F :=
  (RightExactModuleFunctor.idComp F.1).prod (RightExactModuleFunctor.idComp F.2)

abbrev pairRightUnitor (F : D₁) : pairComp F (pairId k C M' N') ≅ F :=
  (RightExactModuleFunctor.compId F.1).prod (RightExactModuleFunctor.compId F.2)

/-- The relative product acting on a pair of module functors and transformations. -/
abbrev pairProduct : D₁ ⥤ (P ⥤ Q) :=
  T.moduleFunctorProduct S ⋙ (rightExactLinear k P Q).ι

local notation "J" A:max B:max => (pairProduct A B)
local notation "b" A:max m:max n:max => (A).tensor.obj.toFunctor.obj (m,n)
local notation "f₁" F:max => (F).1.obj.toFunctor
local notation "f₂" F:max => (F).2.obj.toFunctor

theorem pairProduct_exact (F : D₁) : rightExactLinear k P Q ((J T S).obj F) :=
  (T.mapModuleFunctors S F.1 F.2).property

/-- The inverse of this isomorphism is the pseudofunctor compositor. -/
abbrev pairTensor (F : D₁) (G : D₂) :
    (J T S).obj F ⋙ (J S U).obj G ≅ (J T U).obj (pairComp F G) :=
  T.mapComposite S U F.1 F.2 G.1 G.2

abbrev pairIso (F : D₁) (m : M) (n : N) :
    ((J T S).obj F).obj (b T m n) ≅ b S ((f₁ F).obj m) ((f₂ F).obj n) :=
  T.mapModuleFunctorsApp S F.1 F.2 m n

local notation "a" A:max B:max F:max m:max n:max => pairIso A B F m n

@[reassoc] theorem pairTensor_app (F : D₁) (G : D₂) (m : M) (n : N) :
    (T.pairTensor S U F G).hom.app (b T m n) ≫ (a T U (pairComp F G) m n).hom =
      ((J S U).obj G).map (a T S F m n).hom ≫
        (a S U G ((f₁ F).obj m) ((f₂ F).obj n)).hom :=
  T.mapComposite_app S U F.1 F.2 G.1 G.2 m n

@[reassoc] theorem pairMap_app {F G : D₁} (s : F ⟶ G) (m : M) (n : N) :
    ((J T S).map s).app (b T m n) ≫ (a T S G m n).hom =
      (a T S F m n).hom ≫ S.tensor.obj.toFunctor.map (s.1.hom.hom.app m ×ₘ s.2.hom.hom.app n) :=
  T.moduleFunctorProduct_map_app S s.1 s.2 m n

@[reassoc] theorem pairIso_natural (F : D₁) {m m' : M} {n n' : N}
    (r : m ⟶ m') (s : n ⟶ n') :
    ((J T S).obj F).map (T.tensor.obj.toFunctor.map (r ×ₘ s)) ≫ (a T S F m' n').hom =
      (a T S F m n).hom ≫ S.tensor.obj.toFunctor.map ((f₁ F).map r ×ₘ (f₂ F).map s) :=
  (T.mapModuleFunctorsIso S F.1 F.2).hom.hom.naturality (r ×ₘ s)

theorem pairTensor_left {F F' : D₁} (s : F ⟶ F') (G : D₂) :
    Functor.whiskerRight ((J T S).map s) ((J S U).obj G) ≫ (T.pairTensor S U F' G).hom =
      (T.pairTensor S U F G).hom ≫ (J T U).map (pairWhiskerRight s G) := by
  apply T.ext_of_rightExact (rightExactLinear_comp k R (T.pairProduct_exact S F)
    (S.pairProduct_exact U G)) (T.pairProduct_exact U (pairComp F' G))
  intro m n
  apply (cancel_mono (a T U (pairComp F' G) m n).hom).mp
  change (((J S U).obj G).map (((J T S).map s).app (b T m n)) ≫
    (T.pairTensor S U F' G).hom.app (b T m n)) ≫ _ =
    ((T.pairTensor S U F G).hom.app (b T m n) ≫
      ((J T U).map (pairWhiskerRight s G)).app (b T m n)) ≫ _
  rw [Category.assoc, pairTensor_app, ← Functor.map_comp_assoc, pairMap_app, Functor.map_comp,
    Category.assoc, pairIso_natural, Category.assoc, pairMap_app, pairTensor_app_assoc]
  rfl

theorem pairTensor_right {G G' : D₂} (F : D₁) (s : G ⟶ G') :
    Functor.whiskerLeft ((J T S).obj F) ((J S U).map s) ≫ (T.pairTensor S U F G').hom =
      (T.pairTensor S U F G).hom ≫ (J T U).map (pairWhiskerLeft F s) := by
  apply T.ext_of_rightExact (rightExactLinear_comp k R (T.pairProduct_exact S F)
    (S.pairProduct_exact U G)) (T.pairProduct_exact U (pairComp F G'))
  intro m n
  apply (cancel_mono (a T U (pairComp F G') m n).hom).mp
  change (((J S U).map s).app (((J T S).obj F).obj (b T m n)) ≫
    (T.pairTensor S U F G').hom.app (b T m n)) ≫ _ =
    ((T.pairTensor S U F G).hom.app (b T m n) ≫
      ((J T U).map (pairWhiskerLeft F s)).app (b T m n)) ≫ _
  rw [Category.assoc, pairTensor_app, ← NatTrans.naturality_assoc, pairMap_app,
    Category.assoc, pairMap_app, pairTensor_app_assoc]
  rfl

theorem pairProduct_whisker_left (F : D₁) {G G' : D₂} (s : G ⟶ G') :
    (J T U).map (pairWhiskerLeft F s) = (T.pairTensor S U F G).inv ≫
      Functor.whiskerLeft ((J T S).obj F) ((J S U).map s) ≫ (T.pairTensor S U F G').hom := by
  rw [pairTensor_right, Iso.inv_hom_id_assoc]

theorem pairProduct_whisker_right {F F' : D₁} (s : F ⟶ F') (G : D₂) :
    (J T U).map (pairWhiskerRight s G) = (T.pairTensor S U F G).inv ≫
      Functor.whiskerRight ((J T S).map s) ((J S U).obj G) ≫ (T.pairTensor S U F' G).hom := by
  rw [pairTensor_left, Iso.inv_hom_id_assoc]

theorem pairTensor_assoc (F : D₁) (G : D₂) (H : D₃) :
    Functor.whiskerRight (T.pairTensor S U F G).hom ((J U V).obj H) ≫
      (T.pairTensor U V (pairComp F G) H).hom ≫ (J T V).map (pairAssoc F G H).hom =
    (Functor.associator ((J T S).obj F) ((J S U).obj G) ((J U V).obj H)).hom ≫
      Functor.whiskerLeft ((J T S).obj F) (S.pairTensor U V G H).hom ≫
      (T.pairTensor S V F (pairComp G H)).hom := by
  apply T.ext_of_rightExact (rightExactLinear_comp k W
    (rightExactLinear_comp k R (T.pairProduct_exact S F) (S.pairProduct_exact U G))
    (U.pairProduct_exact V H)) (T.pairProduct_exact V (pairComp F (pairComp G H)))
  intro m n
  apply (cancel_mono (a T V (pairComp F (pairComp G H)) m n).hom).mp
  have h : ((J T V).map (pairAssoc F G H).hom).app (b T m n) ≫
      (a T V (pairComp F (pairComp G H)) m n).hom =
      (a T V (pairComp (pairComp F G) H) m n).hom := by
    rw [pairMap_app]
    change _ ≫ V.tensor.obj.toFunctor.map (𝟙 _) = _
    rw [V.tensor.obj.toFunctor.map_id, Category.comp_id]
  change (((J U V).obj H).map ((T.pairTensor S U F G).hom.app (b T m n)) ≫
    (T.pairTensor U V (pairComp F G) H).hom.app (b T m n) ≫
    ((J T V).map (pairAssoc F G H).hom).app (b T m n)) ≫ _ =
    (𝟙 _ ≫ (S.pairTensor U V G H).hom.app (((J T S).obj F).obj (b T m n)) ≫
      (T.pairTensor S V F (pairComp G H)).hom.app (b T m n)) ≫ _
  rw [Category.id_comp, Category.assoc, Category.assoc, h, pairTensor_app,
    ← Functor.map_comp_assoc, pairTensor_app, Functor.map_comp, Category.assoc,
    Category.assoc, pairTensor_app, ← NatTrans.naturality_assoc, pairTensor_app]
  rfl

theorem pairProduct_associator (F : D₁) (G : D₂) (H : D₃) :
    (J T V).map (pairAssoc F G H).hom =
      (T.pairTensor U V (pairComp F G) H).inv ≫
      Functor.whiskerRight (T.pairTensor S U F G).inv ((J U V).obj H) ≫
      (Functor.associator ((J T S).obj F) ((J S U).obj G) ((J U V).obj H)).hom ≫
      Functor.whiskerLeft ((J T S).obj F) (S.pairTensor U V G H).hom ≫
      (T.pairTensor S V F (pairComp G H)).hom := by
  erw [← pairTensor_assoc, ← Functor.whiskerRight_comp_assoc,
    Iso.inv_hom_id, Functor.whiskerRight_id', Category.id_comp, Iso.inv_hom_id_assoc]

local notation "I₁" => pairId k C M N
local notation "I₂" => pairId k C M' N'

theorem pairTensor_unit_left (F : D₁) :
    (Functor.leftUnitor ((J T S).obj F)).hom = Functor.whiskerRight T.mapIdentity.inv ((J T S).obj F) ≫
      (T.pairTensor T S I₁ F).hom ≫ (J T S).map (pairLeftUnitor F).hom := by
  apply T.ext_of_rightExact (T.pairProduct_exact S F) (T.pairProduct_exact S F)
  intro m n
  apply (cancel_mono (a T S F m n).hom).mp
  have h : ((J T S).map (pairLeftUnitor F).hom).app (b T m n) ≫ (a T S F m n).hom =
      (a T S (pairComp I₁ F) m n).hom := by
    rw [pairMap_app]
    change _ ≫ S.tensor.obj.toFunctor.map (𝟙 _) = _
    rw [S.tensor.obj.toFunctor.map_id, Category.comp_id]
  change 𝟙 _ ≫ _ = (((J T S).obj F).map (T.mapIdentity.inv.app (b T m n)) ≫
    (T.pairTensor T S I₁ F).hom.app (b T m n) ≫
    ((J T S).map (pairLeftUnitor F).hom).app (b T m n)) ≫ _
  rw [Category.assoc, Category.assoc, h, pairTensor_app, ← Functor.map_comp_assoc]
  change _ = ((J T S).obj F).map (T.mapIdentity.inv.app (b T m n) ≫
    (T.mapModuleFunctorsApp T _ _ m n).hom) ≫ _
  rw [← mapIdentity_app, Iso.inv_hom_id_app, ((J T S).obj F).map_id]
  rfl

theorem pairTensor_unit_right (F : D₁) :
    (Functor.rightUnitor ((J T S).obj F)).hom = Functor.whiskerLeft ((J T S).obj F) S.mapIdentity.inv ≫
      (T.pairTensor S S F I₂).hom ≫ (J T S).map (pairRightUnitor F).hom := by
  apply T.ext_of_rightExact (T.pairProduct_exact S F) (T.pairProduct_exact S F)
  intro m n
  apply (cancel_mono (a T S F m n).hom).mp
  have h : ((J T S).map (pairRightUnitor F).hom).app (b T m n) ≫ (a T S F m n).hom =
      (a T S (pairComp F I₂) m n).hom := by
    rw [pairMap_app]
    change _ ≫ S.tensor.obj.toFunctor.map (𝟙 _) = _
    rw [S.tensor.obj.toFunctor.map_id, Category.comp_id]
  change 𝟙 _ ≫ _ = (S.mapIdentity.inv.app (((J T S).obj F).obj (b T m n)) ≫
    (T.pairTensor S S F I₂).hom.app (b T m n) ≫
    ((J T S).map (pairRightUnitor F).hom).app (b T m n)) ≫ _
  rw [Category.assoc, Category.assoc, h, pairTensor_app]
  have he : (a S S I₂ ((f₁ F).obj m) ((f₂ F).obj n)).hom =
      S.mapIdentity.hom.app (b S ((f₁ F).obj m) ((f₂ F).obj n)) :=
    (S.mapIdentity_app _ _).symm
  rw [he]
  erw [← S.mapIdentity.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp]
  rfl

theorem pairProduct_left_unitor (F : D₁) :
    (J T S).map (pairLeftUnitor F).hom = (T.pairTensor T S I₁ F).inv ≫
      Functor.whiskerRight T.mapIdentity.hom ((J T S).obj F) ≫
      (Functor.leftUnitor ((J T S).obj F)).hom := by
  erw [pairTensor_unit_left, ← Functor.whiskerRight_comp_assoc, Iso.hom_inv_id,
    Functor.whiskerRight_id', Category.id_comp, Iso.inv_hom_id_assoc]

theorem pairProduct_right_unitor (F : D₁) :
    (J T S).map (pairRightUnitor F).hom = (T.pairTensor S S F I₂).inv ≫
      Functor.whiskerLeft ((J T S).obj F) S.mapIdentity.hom ≫
      (Functor.rightUnitor ((J T S).obj F)).hom := by
  erw [pairTensor_unit_right, ← Functor.whiskerLeft_comp_assoc, Iso.hom_inv_id,
    Functor.whiskerLeft_id', Category.id_comp, Iso.inv_hom_id_assoc]

end CatLib.RelativeDeligneTensorProduct
