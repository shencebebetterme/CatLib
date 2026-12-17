/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:35:50 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Linearity
public import CatLib.TensorCategory.Module.RightLinearOpposite

/-! # Equivariance of the exterior functor in each variable -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxMonoidal
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u

/-- Construct a module functor from isomorphisms satisfying the equations
with inverse unitors and associators. -/
def ModuleFunctor.ofInverseLaws {C M P : Type*} [Category* C] [Category* M] [Category* P]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C P]
    (F : M ⥤ P) (i : ∀ (X : C) (m : M), X ⊙ₗ F.obj m ≅ F.obj (X ⊙ₗ m))
    (l : ∀ {X X' : C} (f : X ⟶ X') m, f ⊵ₗ F.obj m ≫ (i X' m).hom =
      (i X m).hom ≫ F.map (f ⊵ₗ m))
    (r : ∀ (X : C) {m m' : M} (f : m ⟶ m'), X ⊴ₗ F.map f ≫ (i X m').hom =
      (i X m).hom ≫ F.map (X ⊴ₗ f))
    (a : ∀ (X Y : C) m, (αₗ X Y (F.obj m)).inv ≫ (i (X ⊗ Y) m).hom =
      X ⊴ₗ (i Y m).hom ≫ (i X (Y ⊙ₗ m)).hom ≫ F.map (αₗ X Y m).inv)
    (u : ∀ m, (λₗ[C] (F.obj m)).inv ≫ (i (𝟙_ C) m).hom = F.map (λₗ[C] m).inv) :
    ModuleFunctor C M P := by
  letI : F.LaxLeftLinear C := {
    μₗ X m := (i X m).hom
    μₗ_naturality_left := l
    μₗ_naturality_right := r
    μₗ_associativity := by
      intro X Y m
      apply (cancel_epi (αₗ X Y (F.obj m)).inv).mp
      rw [Iso.inv_hom_id_assoc, ← Category.assoc, a, Category.assoc, Category.assoc,
        ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]
    μₗ_unitality := by
      intro m
      apply (cancel_epi (λₗ[C] (F.obj m)).inv).mp
      rw [Iso.inv_hom_id, ← Category.assoc, u, ← F.map_comp, Iso.inv_hom_id, F.map_id] }
  letI (X : C) (m : M) : IsIso (μₗ F X m) := inferInstanceAs (IsIso (i X m).hom)
  exact {toFunctor := F, linear := ModuleInternalHom.leftLinearOfIsIso F}

namespace FiniteSemisimpleBimoduleCategory.BalancedProduct
variable {k : Type u} [Field k]
    {C D E : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    (S : M.BalancedProduct N)
local notation "T" => S.model
local notation "B" => S.model.tensor.obj
local notation "J" => S.model.endProduct
local notation "L" => leftPair M N
local notation "R" => rightPair M N

/-- The left equivariance of the exterior object. -/
abbrev leftIso (X : C) (m : M.carrier) (n : N.carrier) :
    X ⊙ₗ (B).toFunctor.obj (m,n) ≅ (B).toFunctor.obj (X ⊙ₗ m,n) :=
  (T).pureIso ((L).obj (mop X)) m n

/-- The right equivariance of the exterior object. -/
abbrev rightIso (Y : E) (m : M.carrier) (n : N.carrier) :
    (B).toFunctor.obj (m,n) ⊙ᵣ Y ≅ (B).toFunctor.obj (m,n ⊙ᵣ Y) :=
  (T).pureIso ((R).obj Y) m n

/-- Tensoring with a fixed object of the second category preserves the left action. -/
def firstModule (n : N.carrier) : ModuleFunctor C M.carrier S.space.carrier :=
  ModuleFunctor.ofInverseLaws ((B).first n) (fun X m => S.leftIso X m n)
    (fun f m => (T).endMap_app ((L).map f.mop) m n)
    (fun X _ _ f => (T).pureIso_natural ((L).obj (mop X)) f (𝟙 n))
    (by
      intro X Y m
      let x := mop X
      let y := mop Y
      change ((μ (J) ((L).obj y) ((L).obj x)).app _ ≫
        ((J).map (μ (L) y x)).app _) ≫ ((T).pureIso ((L).obj (y ⊗ x)) m n).hom = _
      rw [Category.assoc, (T).endMap_app]
      change ((T).endTensor _ _).hom.app _ ≫ _ ≫ _ = _
      rw [(T).endTensor_app_assoc]
      change _ ≫ _ ≫ (B).toFunctor.map ((𝟙 _ ≫ (αₗ X Y m).inv) ×ₘ (𝟙 n ≫ 𝟙 n)) = _
      rw [Category.id_comp, Category.id_comp]
      rfl)
    (by
      intro m
      change ((ε (J)).app _ ≫ ((J).map (ε (L))).app _) ≫
        ((T).pureIso ((L).obj (𝟙_ _)) m n).hom = _
      rw [Category.assoc, (T).endMap_app]
      change (ε (J)).app _ ≫ ((T).mapModuleFunctorsApp _ _ _ m n).hom ≫ _ = _
      erw [(T).endProduct_ε_app_assoc]
      change (B).toFunctor.map ((𝟙 _ ≫ (λₗ[C] m).inv) ×ₘ (𝟙 n ≫ 𝟙 n)) = _
      rw [Category.id_comp, Category.id_comp]
      rfl)

/-- Tensoring with a fixed object of the first category preserves the right action. -/
def secondModule (m : M.carrier) : ModuleFunctor Eᴹᵒᵖ N.carrier S.space.carrier :=
  ModuleFunctor.ofInverseLaws ((B).second m) (fun Y n => S.rightIso Y.unmop m n)
    (fun f n => (T).endMap_app ((R).map f.unmop) m n)
    (fun Y _ _ g => (T).pureIso_natural ((R).obj Y.unmop) (𝟙 m) g)
    (by
      intro Y X n
      let x := X.unmop
      let y := Y.unmop
      change ((μ (J) ((R).obj x) ((R).obj y)).app _ ≫
        ((J).map (μ (R) x y)).app _) ≫ ((T).pureIso ((R).obj (x ⊗ y)) m n).hom = _
      rw [Category.assoc, (T).endMap_app]
      change ((T).endTensor _ _).hom.app _ ≫ _ ≫ _ = _
      rw [(T).endTensor_app_assoc]
      change _ ≫ _ ≫ (B).toFunctor.map ((𝟙 m ≫ 𝟙 m) ×ₘ (𝟙 _ ≫ (αᵣ n x y).inv)) = _
      rw [Category.id_comp, Category.id_comp]
      rfl)
    (by
      intro n
      change ((ε (J)).app _ ≫ ((J).map (ε (R))).app _) ≫
        ((T).pureIso ((R).obj (𝟙_ _)) m n).hom = _
      rw [Category.assoc, (T).endMap_app]
      change (ε (J)).app _ ≫ ((T).mapModuleFunctorsApp _ _ _ m n).hom ≫ _ = _
      erw [(T).endProduct_ε_app_assoc]
      change (B).toFunctor.map ((𝟙 m ≫ 𝟙 m) ×ₘ (𝟙 _ ≫ (ρᵣ[E] n).inv)) = _
      rw [Category.id_comp, Category.id_comp]
      rfl)

end FiniteSemisimpleBimoduleCategory.BalancedProduct
end CatLib
