/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:04:42 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeInterchange

/-! # Coherence of the second action with the first -/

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

@[reassoc] theorem cross_nat (X : B) (Y : H) {p q : P} (f : p ⟶ q) :
    letI := T.firstAction F
    X ⊴ₗ ((R).obj Y).map f ≫ (T.interchange F X Y).hom.app q =
      (T.interchange F X Y).hom.app p ≫ ((R).obj Y).map (X ⊴ₗ f) :=
  (T.interchange F X Y).hom.naturality f

theorem cross_left {X Z : B} (a : X ⟶ Z) (Y : H) (p : P) :
    letI := T.firstAction F
    a ⊵ₗ ((R).obj Y).obj p ≫ (T.interchange F Z Y).hom.app p =
      (T.interchange F X Y).hom.app p ≫ ((R).obj Y).map (a ⊵ₗ p) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let U := (R).obj Y
  let g := (curriedAction B P).map a
  refine NatTrans.congr_app (T.ext_of_rightExact
    (rightExactLinear_comp k P (T.second_rex Y) (T.first_rex F X))
    (rightExactLinear_comp k P (T.first_rex F Z) (T.second_rex Y))
    (s := Functor.whiskerLeft U g ≫ (T.interchange F Z Y).hom)
    (t := (T.interchange F X Y).hom ≫ Functor.whiskerRight g U) ?_) p
  intro m n
  let q := (J).obj (m,n)
  change a ⊵ₗ U.obj q ≫ (T.interchange F Z Y).hom.app q =
    (T.interchange F X Y).hom.app q ≫ U.map (a ⊵ₗ q)
  unfold U q
  apply (cancel_mono (((R).obj Y).map (T.firstPoint F Z m n).hom)).mp
  apply (cancel_mono (T.secondIso Y (Z ⊙ₗ m) n).hom).mp
  simp only [Category.assoc]
  rw [interchange_app,← ((R).obj Y).map_comp_assoc,firstPoint_left,
    CategoryTheory.Functor.map_comp,Category.assoc,second_first,← Category.assoc (((R).obj Y).map (T.firstPoint F X m n).hom),
    ← Category.assoc ((T.interchange F X Y).hom.app _),interchange_app,Category.assoc,
    ← action_exchange_assoc,firstPoint_left]

theorem cross_unit (Y : H) (p : P) :
    letI := T.firstAction F
    (λₗ[B] (((R).obj Y).obj p)).hom =
      (T.interchange F (𝟙_ B) Y).hom.app p ≫ ((R).obj Y).map (λₗ[B] p).hom := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let U := (R).obj Y
  let g := (actionUnitNatIso B P).hom
  refine NatTrans.congr_app (T.ext_of_rightExact
    (rightExactLinear_comp k P (T.second_rex Y) (T.first_rex F (𝟙_ B))) (T.second_rex Y)
    (s := Functor.whiskerLeft U g)
    (t := (T.interchange F (𝟙_ B) Y).hom ≫ Functor.whiskerRight g U) ?_) p
  intro m n
  let q := (J).obj (m,n)
  change (λₗ[B] (U.obj q)).hom = (T.interchange F (𝟙_ B) Y).hom.app q ≫ U.map (λₗ[B] q).hom
  unfold U q
  apply (cancel_mono (T.secondIso Y m n).hom).mp
  rw [actionUnitIso_hom_naturality,firstPoint_unit,firstPoint_unit,
    CategoryTheory.Functor.map_comp,Category.assoc,Category.assoc,second_first,← Category.assoc (((R).obj Y).map (T.firstPoint F (𝟙_ B) m n).hom),
    ← Category.assoc ((T.interchange F (𝟙_ B) Y).hom.app _),interchange_app,Category.assoc]

theorem cross_mul (X Z : B) (Y : H) (p : P) :
    letI := T.firstAction F
    (αₗ X Z (((R).obj Y).obj p)).inv ≫ (T.interchange F (X ⊗ Z) Y).hom.app p =
      X ⊴ₗ (T.interchange F Z Y).hom.app p ≫ (T.interchange F X Y).hom.app (Z ⊙ₗ p) ≫
        ((R).obj Y).map (αₗ X Z p).inv := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let U := (R).obj Y
  let g : actionLeft P Z ⋙ actionLeft P X ⟶ actionLeft P (X ⊗ Z) :=
    (((actionAssocNatIso B P).app X).app Z).inv
  refine NatTrans.congr_app (T.ext_of_rightExact
    (rightExactLinear_comp k P (T.second_rex Y)
      (rightExactLinear_comp k P (T.first_rex F Z) (T.first_rex F X)))
    (rightExactLinear_comp k P (T.first_rex F (X ⊗ Z)) (T.second_rex Y))
    (s := Functor.whiskerLeft U g ≫ (T.interchange F (X ⊗ Z) Y).hom)
    (t := Functor.whiskerRight (T.interchange F Z Y).hom (actionLeft P X) ≫
      Functor.whiskerLeft (actionLeft P Z) (T.interchange F X Y).hom ≫
      Functor.whiskerRight g U) ?_) p
  intro m n
  let q := (J).obj (m,n)
  change (αₗ X Z (U.obj q)).inv ≫ (T.interchange F (X ⊗ Z) Y).hom.app q =
      X ⊴ₗ (T.interchange F Z Y).hom.app q ≫ (T.interchange F X Y).hom.app (Z ⊙ₗ q) ≫
        U.map (αₗ X Z q).inv
  unfold U q
  apply (cancel_mono (((R).obj Y).map (T.firstPoint F (X ⊗ Z) m n).hom)).mp
  apply (cancel_mono (T.secondIso Y ((X ⊗ Z) ⊙ₗ m) n).hom).mp
  simp only [Category.assoc]
  rw [interchange_app,← ((R).obj Y).map_comp_assoc,firstPoint_mul,
    tensor_actionHomRight,Category.assoc,Iso.inv_hom_id_assoc,Category.assoc,firstPoint_mul]
  simp only [CategoryTheory.Functor.map_comp,Category.assoc,second_first]
  rw [← Category.assoc ((T.interchange F X Y).hom.app _),← cross_nat,Category.assoc,
    ← Category.assoc (((R).obj Y).map (T.firstPoint F X (Z ⊙ₗ m) n).hom),
    ← Category.assoc ((T.interchange F X Y).hom.app _),interchange_app,Category.assoc,
    ← actionHomRight_comp_assoc X (((R).obj Y).map _),
    ← actionHomRight_comp_assoc X ((T.interchange F Z Y).hom.app _),interchange_app,actionHomRight_comp]
  simp only [Category.assoc]

@[instance_reducible] def secondLinear (Y : H) :
    letI := T.firstAction F
    ((R).obj Y).LeftLinear B := by
  let := T.firstAction F
  let U := (R).obj Y
  let : U.LaxLeftLinear B := {
    μₗ := fun X p => (T.interchange F X Y).hom.app p
    μₗ_naturality_left := fun a p => T.cross_left F a Y p
    μₗ_naturality_right := fun X {_ _} a => T.cross_nat F X Y a
    μₗ_unitality := fun p => T.cross_unit F Y p
    μₗ_associativity := fun X Z p => by
      rw [← Iso.inv_comp_eq,← Category.assoc,T.cross_mul]
      erw [Category.assoc,Category.assoc,← U.map_comp,Iso.inv_hom_id,U.map_id,
        Category.comp_id] }
  let (X : B) (p : P) : IsIso (μₗ U X p) := inferInstanceAs (IsIso ((T.interchange F X Y).app p).hom)
  exact ModuleInternalHom.leftLinearOfIsIso U

end CatLib.RelativeDeligneTensorProduct
