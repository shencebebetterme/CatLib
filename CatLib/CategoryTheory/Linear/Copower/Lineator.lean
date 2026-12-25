/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:25:34 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Copower.TensorAdjunction
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # The canonical comparison for copowers

A linear functor has a natural map `V ⊙ₗ H(X) ⟶ H(V ⊙ₗ X)`.
On each point `v` it applies the functor to the original injection.
-/

@[expose] public section
noncomputable section
namespace CatLib.Copower
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable {k : Type u} [CommRing k] {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
  {V W Z : ModuleCat.{u} k} {X Y Y' : C}
open MonoidalLeftAction
local notation "A" => ModuleCat k
local notation "K" => 𝟙_ (ModuleCat k)
variable [MonoidalLeftAction (ModuleCat.{u} k) C] (p : Generators k C)
variable {D : Type w} [Category.{u} D] [Preadditive D] [Linear k D]
  [MonoidalLeftAction (ModuleCat.{u} k) D] (q : Generators k D)
  (H : C ⥤ D) [H.Additive] [H.Linear k]

def comparison (V : ModuleCat.{u} k) (X : C) : V ⊙ₗ H.obj X ⟶ H.obj (V ⊙ₗ X) :=
  (q.universal V _).desc ((H.mapLinearMap k).comp (p.ι V X))

@[reassoc]
theorem at_point (v : V) (X : C) :
    q.ι V (H.obj X) v ≫ comparison p q H V X = H.map (p.ι V X v) :=
  (q.universal V _).fac _ v

theorem natural_left (a : V ⟶ W) (X : C) :
    a ⊵ₗ H.obj X ≫ comparison p q H W X =
      comparison p q H V X ≫ H.map (a ⊵ₗ X) := by
  apply ext q
  intro v
  rw [q.left_assoc, at_point, at_point_assoc, ← H.map_comp, p.left]

theorem natural_right (V : ModuleCat.{u} k) (f : X ⟶ Y) :
    V ⊴ₗ H.map f ≫ comparison p q H V Y =
      comparison p q H V X ≫ H.map (V ⊴ₗ f) := by
  apply ext q
  intro v
  rw [q.right_assoc, at_point, at_point_assoc, ← H.map_comp, ← p.right, H.map_comp]

theorem associativity (V W : ModuleCat.{u} k) (X : C) :
    comparison p q H (V ⊗ W) X ≫ H.map (αₗ V W X).hom =
      (αₗ V W (H.obj X)).hom ≫ V ⊴ₗ comparison p q H W X ≫ comparison p q H V (W ⊙ₗ X) := by
  apply ext_tensor q
  intro v w
  rw [at_point_assoc, ← H.map_comp, p.assoc, H.map_comp, q.assoc_assoc, q.right_assoc,
    at_point, ← Category.assoc, at_point]

theorem unitality (X : C) :
    (λₗ[A] (H.obj X)).hom = comparison p q H (K) X ≫ H.map (λₗ[A] X).hom := by
  apply ext q
  intro r
  rw [q.unit, at_point_assoc, ← H.map_comp, p.unit, H.map_smul, H.map_id]

@[instance_reducible]
def lax : H.LaxLeftLinear (A) where
  μₗ := comparison p q H
  μₗ_naturality_left := natural_left p q H
  μₗ_naturality_right V _ _ := natural_right p q H V
  μₗ_associativity := associativity p q H
  μₗ_unitality := unitality p q H

def comparisonNat (X : C) :
    actionRight (A) (H.obj X) ⟶ actionRight (A) X ⋙ H where
  app V := comparison p q H V X
  naturality _ _ a := natural_left p q H a X

instance comparison_unit_iso (X : C) : IsIso (comparison p q H (K) X) := by
  have e : comparison p q H (K) X = (λₗ[A] (H.obj X)).hom ≫ H.map (λₗ[A] X).inv := by
    rw [unitality p q H, assoc, ← H.map_comp, Iso.hom_inv_id, H.map_id, comp_id]
  rw [e]
  infer_instance

end CatLib.Copower
