/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:46:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalanceCoherence
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Lifting an ordinary family to a module functor -/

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
variable [(family S.toFunctor).Full] [(family S.toFunctor).Faithful]

/-- Lift the balancing to a strong module structure on the representing family. -/
def liftModule : ModuleFunctor A M C := by
  letI : F.LaxLeftLinear A := {
    μₗ := fun a m => (S.liftedLineator T F e a m).hom
    μₗ_naturality_left := fun g m => by
      simpa only [F.map_id,actionHom_id] using S.liftedLineator_natural T F e g (𝟙 m)
    μₗ_naturality_right := fun a {_ _} h => by
      simpa only [id_actionHom] using S.liftedLineator_natural T F e (𝟙 a) h
    μₗ_associativity := S.liftedLineator_assoc T F e
    μₗ_unitality := S.liftedLineator_unit T F e }
  letI (a : A) (m : M) : IsIso (μₗ F a m) := (S.liftedLineator T F e a m).isIso_hom
  exact { toFunctor := F, linear := ModuleInternalHom.leftLinearOfIsIso (C := A) F }

/-- The original isomorphism of underlying functors respects the lifted balancing. -/
def liftModuleIso : S.pullLeft (S.liftModule T F e) ≅ T :=
  (isoMk (Iso.refl _) (B := S.pullLeft (S.liftModule T F e)) (D := T.transportBalance e) (by
    intro b a m
    change ((S.balance b a (F.obj m)).hom ≫
      S.toFunctor.map (𝟙 b ×ₘ (S.liftedLineator T F e a m).hom)) ≫ 𝟙 _ =
        𝟙 _ ≫ ((T.transportBalance e).balance b a m).hom
    rw [Category.comp_id,Category.id_comp,liftedLineator_comm])) ≪≫ T.transportBalanceIso e
end CatLib.BalancedBifunctor
