/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:45:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneWhiskering
public import CatLib.TwoCategory.Modules.Relative.Basic
public import Mathlib.CategoryTheory.Bicategory.Product

/-! # Bilinearity of induced transformations on relative products

Keep just the two facing actions to apply functoriality of the balanced
product. After restriction to exterior objects, linearity in either
transformation is linearity of a single slice of the universal bifunctor.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite RelativeDeligneTensorProduct
open scoped CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u v
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N N' : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P P' : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)

/-- The two module functors whose lineators enter the balancing. -/
abbrev middlePair (F : M ⟶ M') (G : N ⟶ N') : Pair k D M.carrier N.carrier M'.carrier N'.carrier :=
  ((forgetRight M M').obj F, (forgetLeft N N').obj G)

abbrev middleMap {F F' : M ⟶ M'} {G G' : N ⟶ N'} (s : F ⟶ F') (t : G ⟶ G') :
    middlePair F G ⟶ middlePair F' G' :=
  (forgetRight M M').map s ×ₘ (forgetLeft N N').map t

local notation "A" => T.toRelativeDeligneTensorProduct
local notation "B" => S.toRelativeDeligneTensorProduct

/-- The underlying functor obtained before equipping the output with
the two outer lineators. -/
abbrev tensorUnderlying : (M ⟶ M') × (N ⟶ N') ⥤ (P.carrier ⥤ P'.carrier) :=
  (forgetRight M M').prod (forgetLeft N N') ⋙ (A).pairProduct (B)

local notation "J" => tensorUnderlying T S
local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)
local notation "c" F:max G:max m:max n:max => pairIso (A) (B) (middlePair F G) m n

theorem tensorUnderlying_exact (F : M ⟶ M') (G : N ⟶ N') :
    rightExactLinear k P.carrier P'.carrier ((J).obj (F,G)) :=
  (A).pairProduct_exact (B) (middlePair F G)

@[reassoc] theorem tensorUnderlying_app {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    (s : F ⟶ F') (t : G ⟶ G') (m : M.carrier) (n : N.carrier) :
    ((J).map (s ×ₘ t)).app (x m n) ≫ (c F' G' m n).hom =
      (c F G m n).hom ≫ S.tensor.obj.toFunctor.map (s.hom.hom.app m ×ₘ t.hom.hom.app n) :=
  (A).pairMap_app (B) (middleMap s t) m n

theorem tensorUnderlying_add_left {F F' : M ⟶ M'} (s t : F ⟶ F') (G : N ⟶ N') :
    (J).map ((s + t) ×ₘ 𝟙 G) = (J).map (s ×ₘ 𝟙 G) + (J).map (t ×ₘ 𝟙 G) := by
  apply (A).ext_of_rightExact (tensorUnderlying_exact T S F G) (tensorUnderlying_exact T S F' G)
  intro m n
  apply (cancel_mono (c F' G m n).hom).mp
  rw [NatTrans.app_add, Preadditive.add_comp, tensorUnderlying_app, tensorUnderlying_app, tensorUnderlying_app,
    ← Preadditive.comp_add]
  let L := S.tensor.obj.first (G.obj.toFunctor.obj n)
  let : L.Additive := rightExactFunctor_le_additiveFunctor M'.carrier P'.carrier _
    (S.tensor.property.1 (G.obj.toFunctor.obj n)).1
  exact congrArg (fun a => (c F G m n).hom ≫ a)
    (L.map_add (f := s.hom.hom.app m) (g := t.hom.hom.app m))

theorem tensorUnderlying_smul_left {F F' : M ⟶ M'} (s : F ⟶ F') (G : N ⟶ N') (r : k) :
    (J).map ((r • s) ×ₘ 𝟙 G) = r • (J).map (s ×ₘ 𝟙 G) := by
  apply (A).ext_of_rightExact (tensorUnderlying_exact T S F G) (tensorUnderlying_exact T S F' G)
  intro m n
  apply (cancel_mono (c F' G m n).hom).mp
  rw [NatTrans.app_smul, Linear.smul_comp, tensorUnderlying_app, tensorUnderlying_app,
    ← Linear.comp_smul]
  let L := S.tensor.obj.first (G.obj.toFunctor.obj n)
  let : L.Linear k := (S.tensor.property.1 (G.obj.toFunctor.obj n)).2
  exact congrArg (fun a => (c F G m n).hom ≫ a)
    (L.map_smul r (s.hom.hom.app m))

theorem tensorUnderlying_add_right {G G' : N ⟶ N'} (s t : G ⟶ G') (F : M ⟶ M') :
    (J).map (𝟙 F ×ₘ (s + t)) = (J).map (𝟙 F ×ₘ s) + (J).map (𝟙 F ×ₘ t) := by
  apply (A).ext_of_rightExact (tensorUnderlying_exact T S F G) (tensorUnderlying_exact T S F G')
  intro m n
  apply (cancel_mono (c F G' m n).hom).mp
  rw [NatTrans.app_add, Preadditive.add_comp, tensorUnderlying_app, tensorUnderlying_app, tensorUnderlying_app,
    ← Preadditive.comp_add]
  let L := S.tensor.obj.second (F.obj.toFunctor.obj m)
  let : L.Additive := rightExactFunctor_le_additiveFunctor N'.carrier P'.carrier _
    (S.tensor.property.2 (F.obj.toFunctor.obj m)).1
  exact congrArg (fun a => (c F G m n).hom ≫ a)
    (L.map_add (f := s.hom.hom.app n) (g := t.hom.hom.app n))

theorem tensorUnderlying_smul_right {G G' : N ⟶ N'} (s : G ⟶ G') (F : M ⟶ M') (r : k) :
    (J).map (𝟙 F ×ₘ (r • s)) = r • (J).map (𝟙 F ×ₘ s) := by
  apply (A).ext_of_rightExact (tensorUnderlying_exact T S F G) (tensorUnderlying_exact T S F G')
  intro m n
  apply (cancel_mono (c F G' m n).hom).mp
  rw [NatTrans.app_smul, Linear.smul_comp, tensorUnderlying_app, tensorUnderlying_app,
    ← Linear.comp_smul]
  let L := S.tensor.obj.second (F.obj.toFunctor.obj m)
  let : L.Linear k := (S.tensor.property.2 (F.obj.toFunctor.obj m)).2
  exact congrArg (fun a => (c F G m n).hom ≫ a)
    (L.map_smul r (s.hom.hom.app n))

end CatLib.FiniteSemisimpleBimoduleCategory
