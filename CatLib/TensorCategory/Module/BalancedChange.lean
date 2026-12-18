/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:49:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.TensorCategory.Module.RelativeDeligneFunctor

/-! # Restricting the balancing category along a strong monoidal functor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open Functor.OplaxMonoidal
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (i : A ⥤ B) [i.Monoidal] {M N E : Type*} [Category* M] [Category* N] [Category* E]
    [MonoidalRightAction B M] [MonoidalLeftAction B N]

variable (M) in
@[instance_reducible] def RestrictAction.right : MonoidalRightAction A M :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (i ⋙ MonoidalRightAction.curriedAction B M)

variable (R : BalancedBifunctor B M N E)

/-- Balancing over B implies balancing over A on the restricted actions. -/
def BalancedBifunctor.changeBase :
    letI := RestrictAction.right i M
    letI := RestrictAction.action i N
    BalancedBifunctor A M N E := by
  letI := RestrictAction.right i M
  letI := RestrictAction.action i N
  refine { toFunctor := R.toFunctor
           balance := fun m x n => R.balance m (i.obj x) n
           naturality := fun f g h => by
             have t := R.naturality f (i.map g) h
             rw [MonoidalLeftAction.actionHom_def,MonoidalRightAction.actionHom_def] at t
             exact t
           associativity := ?_
           unit := ?_ }
  · intro m x y n
    change R.toFunctor.map (((m ⊴ᵣ δ i x y) ≫ (αᵣ m (i.obj x) (i.obj y)).hom) ×ₘ 𝟙 n) ≫
      (R.balance _ _ n).hom ≫ (R.balance _ _ _).hom =
        _ ≫ R.toFunctor.map (𝟙 m ×ₘ ((δ i x y ⊵ₗ n) ≫ (αₗ (i.obj x) (i.obj y) n).hom))
    have h := R.naturality (𝟙 m) (δ i x y) (𝟙 n)
    rw [MonoidalRightAction.id_actionHom,MonoidalLeftAction.actionHom_id] at h
    rw [show (_ ≫ _) ×ₘ 𝟙 n =
      ((m ⊴ᵣ δ i x y) ×ₘ 𝟙 n) ≫ ((αᵣ m (i.obj x) (i.obj y)).hom ×ₘ 𝟙 n) by simp,
      show 𝟙 m ×ₘ (_ ≫ _) = (𝟙 m ×ₘ (δ i x y ⊵ₗ n)) ≫
        (𝟙 m ×ₘ (αₗ (i.obj x) (i.obj y) n).hom) by simp,
      R.toFunctor.map_comp,R.toFunctor.map_comp,Category.assoc,R.associativity,
      ← Category.assoc,h,Category.assoc]
  · intro m n
    change (R.balance _ _ _).hom ≫ R.toFunctor.map (𝟙 m ×ₘ ((η i ⊵ₗ n) ≫ (λₗ[B] n).hom)) =
      R.toFunctor.map (((m ⊴ᵣ η i) ≫ (ρᵣ[B] m).hom) ×ₘ 𝟙 n)
    have h := R.naturality (𝟙 m) (η i) (𝟙 n)
    rw [MonoidalRightAction.id_actionHom,MonoidalLeftAction.actionHom_id] at h
    rw [show (_ ≫ _) ×ₘ 𝟙 n =
      ((m ⊴ᵣ η i) ×ₘ 𝟙 n) ≫ ((ρᵣ[B] m).hom ×ₘ 𝟙 n) by simp,
      show 𝟙 m ×ₘ (_ ≫ _) = (𝟙 m ×ₘ (η i ⊵ₗ n)) ≫ (𝟙 m ×ₘ (λₗ[B] n).hom) by simp,
      R.toFunctor.map_comp,R.toFunctor.map_comp,← Category.assoc,← h,Category.assoc,R.unit]

end CatLib
