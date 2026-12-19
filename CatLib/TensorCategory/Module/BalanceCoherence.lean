/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:46:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalanceLineator

/-! # Coherence of the lifted module structure -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped CategoryTheory.Prod MonoidalRightAction MonoidalLeftAction
open BifunctorSubstitution Functor.LaxLeftLinear
set_option maxHeartbeats 650000
variable {A B C M V : Type*} [Category* A] [Category* B] [Category* C] [Category* M] [Category* V]
    [MonoidalCategory A] [MonoidalRightAction A B] [MonoidalLeftAction A C]
    [MonoidalLeftAction A M]
set_option backward.isDefEq.respectTransparency false
variable (S : BalancedBifunctor A B C V) (T : BalancedBifunctor A B M V)
    (F : M ⥤ C) (e : (substitute M S.toFunctor).obj F ≅ T.toFunctor)

theorem map_second_comp (b : B) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    S.toFunctor.map (𝟙 b ×ₘ (f ≫ g)) =
      S.toFunctor.map (𝟙 b ×ₘ f) ≫ S.toFunctor.map (𝟙 b ×ₘ g) := by
  rw [← S.toFunctor.map_comp]
  simp

theorem map_second_ext [(family S.toFunctor).Faithful] {x y : C} {f g : x ⟶ y}
    (h : ∀ b, S.toFunctor.map (𝟙 b ×ₘ f) = S.toFunctor.map (𝟙 b ×ₘ g)) : f = g :=
  (family S.toFunctor).map_injective (NatTrans.ext (funext h))

@[reassoc] theorem balance_natural_second (b : B) {a a' : A} {x y : C}
    (g : a ⟶ a') (h : x ⟶ y) :
    (S.balance b a x).hom ≫ S.toFunctor.map (𝟙 b ×ₘ (g ⊙ₗₘ h)) =
      S.toFunctor.map ((𝟙 b ⊙ᵣₘ g) ×ₘ h) ≫ (S.balance b a' y).hom :=
  (S.naturality _ _ _).symm

variable [(family S.toFunctor).Full] [(family S.toFunctor).Faithful]

theorem liftedLineator_natural {a a' : A} {m n : M} (g : a ⟶ a') (h : m ⟶ n) :
    (g ⊙ₗₘ F.map h) ≫ (S.liftedLineator T F e a' n).hom =
      (S.liftedLineator T F e a m).hom ≫ F.map (g ⊙ₗₘ h) := by
  apply S.map_second_ext
  intro b
  apply (cancel_epi (S.balance b a (F.obj m)).hom).mp
  rw [map_second_comp,map_second_comp,balance_natural_second_assoc,liftedLineator_comm,
    liftedLineator_comm_assoc]
  exact (T.transportBalance e).naturality (𝟙 b) g h

theorem liftedLineator_unit (m : M) :
    (λₗ[A] (F.obj m)).hom =
      (S.liftedLineator T F e (𝟙_ A) m).hom ≫ F.map (λₗ[A] m).hom := by
  apply S.map_second_ext
  intro b
  apply (cancel_epi (S.balance b (𝟙_ A) (F.obj m)).hom).mp
  rw [map_second_comp,S.unit,liftedLineator_comm_assoc]
  have h := (T.transportBalance e).unit b m
  change _ = S.toFunctor.map ((ρᵣ[A] b).hom ×ₘ F.map (𝟙 m)) at h
  rw [F.map_id] at h
  exact h.symm

theorem liftedLineator_assoc (a d : A) (m : M) :
    (S.liftedLineator T F e (a ⊗ d) m).hom ≫ F.map (αₗ a d m).hom =
      (αₗ a d (F.obj m)).hom ≫ a ⊴ₗ (S.liftedLineator T F e d m).hom ≫
        (S.liftedLineator T F e a (d ⊙ₗ m)).hom := by
  apply S.map_second_ext
  intro b
  apply (cancel_epi (S.balance b (a ⊗ d) (F.obj m)).hom).mp
  simp only [map_second_comp]
  have w := S.balance_natural_second b (𝟙 a) (S.liftedLineator T F e d m).hom
  simp only [id_actionHom,MonoidalRightAction.actionHom_id,MonoidalRightAction.id_actionHomLeft] at w
  rw [liftedLineator_comm_assoc,← reassoc_of% S.associativity,reassoc_of% w,
    liftedLineator_comm,liftedLineator_comm_assoc]
  have h := (T.transportBalance e).associativity b a d m
  change S.toFunctor.map ((αᵣ b a d).hom ×ₘ F.map (𝟙 m)) ≫ _ = _ at h
  rw [F.map_id] at h
  exact h.symm
end CatLib.BalancedBifunctor
