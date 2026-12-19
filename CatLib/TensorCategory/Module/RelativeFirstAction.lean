/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:57:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativePairMonoidal
public import CatLib.TensorCategory.Module.EndofunctorRestriction
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor

/-! # The first action on a relative Deligne product -/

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

abbrev firstFunctor := F ⋙ reversedFunctor T.firstEnd

@[instance_reducible] def firstAction : MonoidalLeftAction B P :=
  actionOfMonoidalFunctorToEndofunctorMop (T.firstFunctor F)

def firstPoint (X : B) (m : M) (n : N) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    X ⊙ₗ (J).obj (m,n) ≅ (J).obj (X ⊙ₗ m,n) :=
  T.firstIso (F.obj X).unmop m n

@[reassoc] theorem firstPoint_left {X Y : B} (a : X ⟶ Y) (m : M) (n : N) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    a ⊵ₗ (J).obj (m,n) ≫ (T.firstPoint F Y m n).hom =
      (T.firstPoint F X m n).hom ≫ (J).map ((a ⊵ₗ m) ×ₘ 𝟙 n) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  exact T.pairMap_app T ((F.map a).unmop ×ₘ 𝟙 (𝟙_ (H))) m n

@[reassoc] theorem firstPoint_right (X : B) {m m' : M} {n n' : N} (a : m ⟶ m') (b : n ⟶ n') :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    X ⊴ₗ (J).map (a ×ₘ b) ≫ (T.firstPoint F X m' n').hom =
      (T.firstPoint F X m n).hom ≫ (J).map ((X ⊴ₗ a) ×ₘ b) :=
  T.pairIso_natural T ((F.obj X).unmop,𝟙_ (H)) a b

theorem first_rex (X : B) :
    letI := T.firstAction F
    rightExactLinear k P P (actionLeft P X) :=
  T.pairProduct_exact T ((F.obj X).unmop,𝟙_ (H))

def orbitIso (m : M) (n : N) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    actionRight B ((J).obj (m,n)) ≅ actionRight B m ⋙ Prod.sectL M n ⋙ (J) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  exact NatIso.ofComponents (fun X => T.firstPoint F X m n)
    (fun a => T.firstPoint_left F a m n)

open Functor.LaxMonoidal Functor.OplaxMonoidal
local notation "J₁" => RightExactModuleFunctor Cᴹᵒᵖ M M k

theorem firstPoint_unit (m : M) (n : N) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    (λₗ[B] ((J).obj (m,n))).hom = (T.firstPoint F (𝟙_ B) m n).hom ≫
      (J).map ((λₗ[B] m).hom ×ₘ 𝟙 n) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let s := (η F).unmop ×ₘ 𝟙 (𝟙_ (H))
  change ((T.pairProduct T).map s).app ((J).obj (m,n)) ≫
    ((T.pairProduct T).map (𝟙 (𝟙_ (J₁),𝟙_ (H)))).app ((J).obj (m,n)) ≫
      T.mapIdentity.hom.app ((J).obj (m,n)) = _
  erw [CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp,mapIdentity_app]
  have e : (λₗ[B] m).hom = (η F).unmop.hom.hom.app m := by
    change (η F).unmop.hom.hom.app m ≫ 𝟙 _ = _
    rw [Category.comp_id]
  rw [e]
  exact T.pairMap_app T s m n

theorem firstTensor_app (X Y : J₁) (m : M) (n : N) :
    (μ T.firstEnd X Y).app ((J).obj (m,n)) ≫ (T.firstIso (X ⊗ Y) m n).hom =
    (T.firstEnd.obj Y).map (T.firstIso X m n).hom ≫
      (T.firstIso Y (X.obj.toFunctor.obj m) n).hom := by
  let s := (𝟙 (X ⊗ Y)) ×ₘ (λ_ (𝟙_ (H))).hom
  change ((T.pairTensor T T (X,𝟙_ (H)) (Y,𝟙_ (H))).hom.app ((J).obj (m,n)) ≫
    ((T.pairProduct T).map s).app ((J).obj (m,n))) ≫
    (T.pairIso T (X ⊗ Y,𝟙_ (H)) m n).hom = _
  erw [Category.assoc,T.pairMap_app T s]
  change _ ≫ _ ≫ (J).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id,Category.comp_id]
  exact T.pairTensor_app T T (X,𝟙_ (H)) (Y,𝟙_ (H)) m n

theorem firstPoint_mul (X Y : B) (m : M) (n : N) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    (αₗ X Y ((J).obj (m,n))).inv ≫ (T.firstPoint F (X ⊗ Y) m n).hom =
    X ⊴ₗ (T.firstPoint F Y m n).hom ≫ (T.firstPoint F X (Y ⊙ₗ m) n).hom ≫
      (J).map ((αₗ X Y m).inv ×ₘ 𝟙 n) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let s := (μ F X Y).unmop ×ₘ 𝟙 (𝟙_ (H))
  change ((μ T.firstEnd (F.obj Y).unmop (F.obj X).unmop).app ((J).obj (m,n)) ≫
    ((T.pairProduct T).map s).app ((J).obj (m,n))) ≫
    (T.pairIso T ((F.obj (X ⊗ Y)).unmop,𝟙_ (H)) m n).hom = _
  erw [Category.assoc,T.pairMap_app T s]
  erw [← Category.assoc,T.firstTensor_app,Category.assoc]
  have e : (αₗ X Y m).inv = (μ F X Y).unmop.hom.hom.app m := by
    change 𝟙 _ ≫ (μ F X Y).unmop.hom.hom.app m = _
    rw [Category.id_comp]
  rw [e]
  rfl

@[instance_reducible] def firstLinear (n : N) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    (Prod.sectL M n ⋙ (J)).LeftLinear B := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let R := Prod.sectL M n ⋙ (J)
  let : R.LaxLeftLinear B := {
    μₗ := fun X m => (T.firstPoint F X m n).hom
    μₗ_naturality_left := fun a m => T.firstPoint_left F a m n
    μₗ_naturality_right := fun X {_ _} a => T.firstPoint_right F X a (𝟙 n)
    μₗ_unitality := fun m => T.firstPoint_unit F m n
    μₗ_associativity := fun X Y m => by
      erw [← Iso.inv_comp_eq,← Category.assoc,T.firstPoint_mul F X Y m n]
      change (_ ≫ _ ≫ R.map (αₗ X Y m).inv) ≫ R.map (αₗ X Y m).hom = _
      erw [Category.assoc,Category.assoc,← R.map_comp,Iso.inv_hom_id,R.map_id,
        Category.comp_id] }
  let (X : B) (m : M) : IsIso (μₗ R X m) := inferInstanceAs (IsIso (T.firstPoint F X m n).hom)
  exact ModuleInternalHom.leftLinearOfIsIso R

/-- Varying the other input gives transformations of B-module functors. -/
def firstFamily :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    N ⥤ ModuleFunctor B M P := by
  let := RestrictAction.action F M
  let := T.firstAction F
  exact {
    obj n := { toFunctor := Prod.sectL M n ⋙ (J), linear := T.firstLinear F n }
    map {n n'} f := {
      hom := {
        app m := (J).map (𝟙 m ×ₘ f)
        naturality := by
          intro m m' a
          change (J).map (a ×ₘ 𝟙 n) ≫ _ = _ ≫ (J).map (a ×ₘ 𝟙 n')
          rw [← (J).map_comp,← (J).map_comp]
          congr 1
          ext <;> simp }
      comm := fun X m => by
        have e := T.firstPoint_right F X (𝟙 m) f
        rw [actionHomRight_id] at e
        exact e.symm }
    map_id n := by
      apply ModuleFunctor.Hom.ext
      ext m
      exact (J).map_id (m,n)
    map_comp {n n' n''} f g := by
      apply ModuleFunctor.Hom.ext
      ext m
      change (J).map (𝟙 m ×ₘ (f ≫ g)) = (J).map (𝟙 m ×ₘ f) ≫ (J).map (𝟙 m ×ₘ g)
      rw [← (J).map_comp]
      congr 1
      ext <;> simp }

end CatLib.RelativeDeligneTensorProduct
