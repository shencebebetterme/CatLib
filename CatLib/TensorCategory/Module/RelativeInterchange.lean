/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:03:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeFirstAction

/-! # Interchange of actions on the two factors of a relative Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [MonoidalCategory C] [MonoidalCategory B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]
local notation "J" => T.tensor.obj.toFunctor
local notation "H" => RightExactModuleFunctor C N N k
local notation "G" => RightExactModuleFunctor Cᴹᵒᵖ M M k
local notation "R" => T.secondEnd
local notation "S" => T.firstEnd
open Functor.LaxMonoidal Functor.OplaxMonoidal

def firstSecond (X : G) (Y : H) :
    (S).obj X ⋙ (R).obj Y ≅ (T.pairProduct T).obj (X,Y) :=
  T.pairTensor T T (X,𝟙_ (H)) (𝟙_ (G),Y) ≪≫
    (T.pairProduct T).mapIso ((ρ_ X).prod (λ_ Y))

def secondFirst (X : G) (Y : H) :
    (R).obj Y ⋙ (S).obj X ≅ (T.pairProduct T).obj (X,Y) :=
  T.pairTensor T T (𝟙_ (G),Y) (X,𝟙_ (H)) ≪≫
    (T.pairProduct T).mapIso ((λ_ X).prod (ρ_ Y))

@[reassoc] theorem firstSecond_app (X : G) (Y : H) (m : M) (n : N) :
    (T.firstSecond X Y).hom.app ((J).obj (m,n)) ≫ (T.pairIso T (X,Y) m n).hom =
    ((R).obj Y).map (T.firstIso X m n).hom ≫ (T.secondIso Y (X.obj.toFunctor.obj m) n).hom := by
  let s := (ρ_ X).hom ×ₘ (λ_ Y).hom
  change (_ ≫ ((T.pairProduct T).map s).app ((J).obj (m,n))) ≫ _ = _
  erw [Category.assoc,T.pairMap_app T s]
  change _ ≫ _ ≫ (J).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id,Category.comp_id]
  exact T.pairTensor_app T T (X,𝟙_ (H)) (𝟙_ (G),Y) m n

@[reassoc] theorem secondFirst_app (X : G) (Y : H) (m : M) (n : N) :
    (T.secondFirst X Y).hom.app ((J).obj (m,n)) ≫ (T.pairIso T (X,Y) m n).hom =
    ((S).obj X).map (T.secondIso Y m n).hom ≫ (T.firstIso X m (Y.obj.toFunctor.obj n)).hom := by
  let s := (λ_ X).hom ×ₘ (ρ_ Y).hom
  change (_ ≫ ((T.pairProduct T).map s).app ((J).obj (m,n))) ≫ _ = _
  erw [Category.assoc,T.pairMap_app T s]
  change _ ≫ _ ≫ (J).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id,Category.comp_id]
  exact T.pairTensor_app T T (𝟙_ (G),Y) (X,𝟙_ (H)) m n

def interchange (X : B) (Y : H) :
    letI := T.firstAction F
    (R).obj Y ⋙ actionLeft P X ≅ actionLeft P X ⋙ (R).obj Y :=
  T.secondFirst (F.obj X).unmop Y ≪≫ (T.firstSecond (F.obj X).unmop Y).symm

@[reassoc] theorem interchange_app (X : B) (Y : H) (m : M) (n : N) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    (T.interchange F X Y).hom.app ((J).obj (m,n)) ≫
      ((R).obj Y).map (T.firstPoint F X m n).hom ≫ (T.secondIso Y (X ⊙ₗ m) n).hom =
    X ⊴ₗ (T.secondIso Y m n).hom ≫ (T.firstPoint F X m (Y.obj.toFunctor.obj n)).hom := by
  let := RestrictAction.action F M
  let := T.firstAction F
  unfold firstPoint interchange
  erw [← T.firstSecond_app (F.obj X).unmop Y m n]
  simp only [Iso.trans_hom,NatTrans.comp_app,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_app_assoc,secondFirst_app]
  rfl

@[reassoc] theorem second_naturality (Y : H) {m m' : M} {n n' : N} (a : m ⟶ m') (b : n ⟶ n') :
    ((R).obj Y).map ((J).map (a ×ₘ b)) ≫ (T.secondIso Y m' n').hom =
      (T.secondIso Y m n).hom ≫ (J).map (a ×ₘ Y.obj.toFunctor.map b) :=
  T.pairIso_natural T (𝟙_ (G),Y) a b

@[reassoc] theorem second_first (Y : H) {m m' : M} (a : m ⟶ m') (n : N) :
    ((R).obj Y).map ((J).map (a ×ₘ 𝟙 n)) ≫ (T.secondIso Y m' n).hom =
      (T.secondIso Y m n).hom ≫ (J).map (a ×ₘ 𝟙 (Y.obj.toFunctor.obj n)) := by
  rw [second_naturality,CategoryTheory.Functor.map_id]

@[reassoc] theorem second_map {Y Z : H} (a : Y ⟶ Z) (m : M) (n : N) :
    ((R).map a).app ((J).obj (m,n)) ≫ (T.secondIso Z m n).hom =
      (T.secondIso Y m n).hom ≫ (J).map (𝟙 m ×ₘ a.hom.hom.app n) :=
  T.pairMap_app T (𝟙 (𝟙_ (G)) ×ₘ a) m n

theorem second_rex (Y : H) : rightExactLinear k P P ((R).obj Y) :=
  T.pairProduct_exact T (𝟙_ (G),Y)

end CatLib.RelativeDeligneTensorProduct
