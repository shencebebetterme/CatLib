/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:14:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Restriction

/-! # Switching left modules to right modules with the antipode -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Switch
open scoped MonObj ComonObj HopfObj
variable [BraidedCategory C] (A : C) [HopfObj A]
local notation "R" => Augmented.T (RightAlgebra.action A)
local notation "L" => Augmented.T (CentralBialg.realize (CentralBialg.ofBraided A))

def turn (X : C) : X ⊗ A ⟶ A ⊗ X := X ◁ 𝒮[A] ≫ (β_ X A).hom

theorem natural {X Y : C} (f : X ⟶ Y) :
    f ▷ A ≫ turn A Y = turn A X ≫ A ◁ f := by
  rw [turn,turn,← whisker_exchange_assoc,braiding_naturality_left,assoc]

theorem unit (X : C) :
    (R).η.app X ≫ turn A X = (L).η.app X := by
  rw [RightAlgebra.action_unit,turn,assoc,← whiskerLeft_comp_assoc,HopfObj.one_antipode,
    braiding_naturality_right,braiding_tensorUnit_right]
  simp
  rfl

theorem mul (X : C) :
    (R).μ.app X ≫ turn A X =
      turn A X ▷ A ≫ turn A (A ⊗ X) ≫ (L).μ.app X := by
  change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ _ =
    _ ≫ _ ≫ (α_ A A X).inv ≫ μ[A] ▷ X
  rw [turn,turn,assoc,← whiskerLeft_comp_assoc,HopfObj.mul_antipode,braiding_naturality_right,
    comp_whiskerRight,assoc,← braiding_naturality_right_assoc,
    braiding_tensor_right_hom]
  conv_rhs => rw [← whisker_exchange_assoc,braiding_tensor_left_hom]
  simp only [MonoidalCategory.tensorHom_def',whiskerLeft_comp,comp_whiskerRight,assoc]
  monoidal

variable [IsIso 𝒮[A]]

instance turn_iso (X : C) : IsIso (turn A X) := by unfold turn; infer_instance

def swap : (R) ≅ (L) :=
  MonadIso.mk (NatIso.ofComponents (fun X => asIso (turn A X)) (fun f => natural A f))
    (unit A) (fun X => (mul A X).trans (assoc _ _ _).symm)

open MonoidalOpposite

instance mop_iso : (mopFunctor C).IsIso where
  faithful := ⟨fun h => congrArg Quiver.Hom.unmop h⟩
  full := ⟨fun f => ⟨f.unmop,rfl⟩⟩
  bijective_obj := ⟨fun _ _ h => congrArg unmop h,fun M => ⟨unmop M,rfl⟩⟩

instance unmop_iso : (unmopFunctor C).IsIso where
  faithful := ⟨fun h => congrArg Quiver.Hom.mop h⟩
  full := ⟨fun f => ⟨f.mop,rfl⟩⟩
  bijective_obj := ⟨fun _ _ h => congrArg mop h,fun M => ⟨mop M,rfl⟩⟩

def functor : (L).Algebraᴹᵒᵖ ⥤ (R).Algebra :=
  unmopFunctor _ ⋙ Monad.algebraFunctorOfMonadHom (swap A).hom

instance iso : (functor A).IsIso := by
  let e := swap A
  let : (Monad.algebraFunctorOfMonadHom e.hom).IsEquivalence :=
    inferInstanceAs (Monad.algebraEquivOfIsoMonads e).inverse.IsEquivalence
  let : (Monad.algebraFunctorOfMonadHom e.hom).IsIso := by
    refine { bijective_obj := ?_ }
    constructor
    · suffices ∀ M : (L).Algebra, (Monad.algebraFunctorOfMonadHom e.inv).obj
          ((Monad.algebraFunctorOfMonadHom e.hom).obj M) = M from Function.LeftInverse.injective this
      rintro ⟨X,a,u,t⟩
      change (⟨X,e.inv.app X ≫ e.hom.app X ≫ a,_,_⟩ : (L).Algebra) = _
      congr 1
      exact (MonadIso.toNatIso e).inv_hom_id_app_assoc X a
    · rintro ⟨X,a,u,t⟩
      refine ⟨(Monad.algebraFunctorOfMonadHom e.inv).obj ⟨X,a,u,t⟩,?_⟩
      change (⟨X,e.hom.app X ≫ e.inv.app X ≫ a,_,_⟩ : (R).Algebra) = _
      congr 1
      exact (MonadIso.toNatIso e).hom_inv_id_app_assoc X a
  unfold functor
  infer_instance

end Switch
end CatLib.Bimonad
