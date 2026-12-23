/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:32:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Centralizable
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OplaxMonad
public import CatLib.CategoryTheory.Monoidal.Bimonad.Free

/-! # The lifted monad of a pair -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : T.Algebra ⥤ T.Algebra}
local notation "U" => T.forget
local notation "F" => T.free
variable [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra]
set_option maxHeartbeats 550000
open Functor.OplaxMonoidal
variable [Q.OplaxMonoidal] (P : Centralizer (cross Q)) (M : T.Algebra)
local notation "Z₀" => Universal.obj (P M.A)
local notation "p₀" => lifted P

omit [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra] [Q.OplaxMonoidal] in
theorem two_inputs {X Y A B D E V W : C} (a : A ⟶ D) (b : B ⟶ E)
    (f : X ⊗ D ⟶ V ⊗ Y) (g : Y ⊗ E ⟶ W ⊗ Y) :
    (X ◁ a ≫ f) ▷ B ≫ (α_ _ _ _).hom ≫ V ◁ (Y ◁ b ≫ g) =
      (α_ X A B).hom ≫ X ◁ (a ⊗ₘ b) ≫ (α_ X D E).inv ≫
        f ▷ E ≫ (α_ _ _ _).hom ≫ V ◁ g := by
  rw [comp_whiskerRight,assoc,whiskerLeft_comp,← associator_naturality_right_assoc,
    ← whisker_exchange_assoc,MonoidalCategory.tensorHom_def]
  monoidal

omit [RightRigidCategory C] [RigidCategory T.Algebra] in
theorem cross_eta : η (cross Q) =
    (Q.map (action (𝟙_ T.Algebra))).f ≫ (η Q).f := by
  change (Q.map (η (F))).f ≫ (η Q).f ≫ 𝟙 _ = _
  rw [comp_id]
  rfl

omit [RightRigidCategory C] [RigidCategory T.Algebra] in
theorem cross_delta (A B : C) : δ (cross Q) A B =
    (Q.map (δ (F) A B)).f ≫ (δ Q (T.free.obj A) (T.free.obj B)).f := by
  change (Q.map (δ (F) A B)).f ≫ (δ Q (T.free.obj A) (T.free.obj B)).f ≫ 𝟙 _ = _
  rw [comp_id]

theorem lifted_unit : ((p₀).unit M).f = P.unit M.A := by
  change (ρ_ M.A).inv ≫ ((P M.A).part.app (𝟙_ C) ≫ (Q.map (action (𝟙_ T.Algebra))).f ▷ (Z₀)) ≫
      (η Q).f ▷ (Z₀) ≫ (λ_ (Z₀)).hom = _
  rw [Centralizer.unit,cross_eta,comp_whiskerRight,assoc,assoc]

omit [Q.OplaxMonoidal] in
@[reassoc]
theorem lifted_free_tensor (A B : C) :
    M.A ◁ (T.η.app A ⊗ₘ T.η.app B) ≫
        (((p₀) M).part.app (T.free.obj A ⊗ T.free.obj B)).f =
      (P M.A).part.app (A ⊗ B) ≫ (Q.map (δ (F) A B)).f ▷ (Z₀) := by
  have h := congrArg T.forget.map ((p₀).part_nat M (δ (F) A B))
  change M.A ◁ δ T.toFunctor A B ≫ _ = _ ≫ _ at h
  have t : T.η.app (A ⊗ B) ≫ δ T.toFunctor A B = T.η.app A ⊗ₘ T.η.app B :=
    IsBimonad.unit_tensor _ _
  rw [← t,whiskerLeft_comp,assoc,h]
  erw [← assoc,lifted_free]
  rfl

theorem lifted_crossing (B : C) :
    (Z₀) ◁ T.η.app B ≫ ((p₀).crossing M (T.free.obj B)).f = P.crossing M.A B := by
  apply P.tensor_ext M.A
  intro A
  erw [P.cross,← lifted_free M P A,two_inputs]
  have h := congrArg T.forget.map ((p₀).cross M (T.free.obj A) (T.free.obj B))
  change (((p₀) M).part.app (T.free.obj A)).f ▷ T.obj B ≫ (α_ _ (Z₀) _).hom ≫
    (Q.obj (T.free.obj A)).A ◁ ((p₀).crossing M (T.free.obj B)).f =
      (α_ M.A (T.obj A) (T.obj B)).hom ≫
        (((p₀) M).part.app (T.free.obj A ⊗ T.free.obj B)).f ≫
          (δ Q (T.free.obj A) (T.free.obj B)).f ▷ (Z₀) ≫ (α_ _ _ _).hom at h
  erw [h,Iso.inv_hom_id_assoc,lifted_free_tensor_assoc,Centralizer.split,cross_delta,
    comp_whiskerRight,assoc]
  rfl

theorem lifted_mul : ((p₀).mul M).f = P.mul M.A := by
  apply (P (Z₀)).hom_ext
  intro B
  have h := congrArg T.forget.map ((p₀).mul_spec M (T.free.obj B))
  change (((p₀) ((p₀) M).obj).part.app (T.free.obj B)).f ≫
      (Q.obj (T.free.obj B)).A ◁ ((p₀).mul M).f = ((p₀).crossing M (T.free.obj B)).f at h
  erw [P.mul_spec,← lifted_free ((p₀) M).obj P B,assoc,h,lifted_crossing]

end Pair
end CatLib.HopfDouble
