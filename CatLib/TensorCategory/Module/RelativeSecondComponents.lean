/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:09:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeSecondAction

/-! # Recovering transformations on a relative product from a generating slice -/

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

variable {Y Z : RightExactModuleFunctor C N N k}
    (a : T.secondEnd.obj Y ⟶ T.secondEnd.obj Z)
local notation "U" => Y.obj.toFunctor
local notation "V" => Z.obj.toFunctor
def component (m : M) (n : N) :
    (J).obj (m,(U).obj n) ⟶ (J).obj (m,(V).obj n) :=
  (T.secondIso Y m n).inv ≫ a.app ((J).obj (m,n)) ≫ (T.secondIso Z m n).hom

@[reassoc] theorem component_app (m : M) (n : N) :
    (T.secondIso Y m n).hom ≫ T.component a m n =
    a.app ((J).obj (m,n)) ≫ (T.secondIso Z m n).hom := by
  unfold component
  rw [Iso.hom_inv_id_assoc]

@[reassoc] theorem component_nat {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (J).map (f ×ₘ (U).map g) ≫ T.component a m' n' =
    T.component a m n ≫ (J).map (f ×ₘ (V).map g) := by
  apply (cancel_epi (T.secondIso Y m n).hom).mp
  rw [← Category.assoc,← second_naturality,Category.assoc,component_app,
    a.naturality_assoc,component_app_assoc,second_naturality]

@[reassoc] theorem component_first {m m' : M} (f : m ⟶ m') (n : N) :
    (J).map (f ×ₘ 𝟙 ((U).obj n)) ≫ T.component a m' n =
    T.component a m n ≫ (J).map (f ×ₘ 𝟙 ((V).obj n)) := by
  simpa using T.component_nat a f (𝟙 n)

variable (comm : letI := T.firstAction F
    ∀ (X : B) (p : P), (T.interchange F X Y).hom.app p ≫ a.app (X ⊙ₗ p) =
      X ⊴ₗ a.app p ≫ (T.interchange F X Z).hom.app p)

include comm in
theorem component_action (X : B) (m : M) (n : N) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    (T.firstPoint F X m ((U).obj n)).hom ≫ T.component a (X ⊙ₗ m) n =
      X ⊴ₗ T.component a m n ≫ (T.firstPoint F X m ((V).obj n)).hom := by
  let := RestrictAction.action F M
  let := T.firstAction F
  apply (cancel_epi (X ⊴ₗ (T.secondIso Y m n).hom)).mp
  rw [← Category.assoc,← interchange_app,Category.assoc,Category.assoc,component_app,
    a.naturality_assoc,← Category.assoc]
  erw [comm X ((J).obj (m,n)),Category.assoc,interchange_app,
    ← actionHomRight_comp_assoc X (T.secondIso Y m n).hom,component_app,
    actionHomRight_comp,Category.assoc]

include comm in
theorem component_generated (m : M)
    (gen : letI := RestrictAction.action F M
      ∀ r : M, ∃ (X : B) (p : X ⊙ₗ m ⟶ r), Epi p)
    (n : N) (g : (U).obj n ⟶ (V).obj n)
    (eq : T.component a m n = (J).map (𝟙 m ×ₘ g)) (r : M) :
    T.component a r n = (J).map (𝟙 r ×ₘ g) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  obtain ⟨X,p,hp⟩ := gen r
  have e := T.component_action F a comm X m n
  rw [eq,firstPoint_right,actionHomRight_id] at e
  have b := (cancel_epi (T.firstPoint F X m ((U).obj n)).hom).mp e
  let K := Prod.sectL M ((U).obj n) ⋙ (J)
  let : PreservesFiniteColimits K := (T.tensor.property.1 _).1
  have : Epi ((J).map (p ×ₘ 𝟙 ((U).obj n))) := inferInstanceAs (Epi (K.map p))
  apply (cancel_epi ((J).map (p ×ₘ 𝟙 ((U).obj n)))).mp
  rw [component_first,b,← (J).map_comp,← (J).map_comp]
  congr 1
  ext <;> simp

local notation "D" => T.tensor.obj.balance

@[reassoc] theorem second_balance (Y : H) (m : M) (x : C) (n : N) :
    ((R).obj Y).map ((D) m x n).hom ≫ (T.secondIso Y m (x ⊙ₗ n)).hom =
    (T.secondIso Y (m ⊙ᵣ x) n).hom ≫ ((D) m x (Y.obj.toFunctor.obj n)).hom ≫
      (J).map (𝟙 m ×ₘ μₗ Y.obj.toFunctor x n) := by
  have e := (T.mapModuleFunctorsIso T (𝟙_ (G)) Y).hom.comm m x n
  rw [mapExterior_balance] at e
  change _ = _ ≫ (J).map (𝟙 _) ≫ _ at e
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at e
  exact e

theorem component_balance (m : M) (x : C) (n : N) :
    ((D) m x ((U).obj n)).hom ≫ (J).map (𝟙 m ×ₘ μₗ (U) x n) ≫ T.component a m (x ⊙ₗ n) =
    T.component a (m ⊙ᵣ x) n ≫ ((D) m x ((V).obj n)).hom ≫ (J).map (𝟙 m ×ₘ μₗ (V) x n) := by
  apply (cancel_epi (T.secondIso Y (m ⊙ᵣ x) n).hom).mp
  rw [← Category.assoc (((D) m x ((U).obj n)).hom),← Category.assoc,
    ← second_balance,Category.assoc,component_app,a.naturality_assoc,second_balance,component_app_assoc]

end CatLib.RelativeDeligneTensorProduct
