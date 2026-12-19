/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:45:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.TransportBalance

/-! # Recovering a module lineator from a balanced pairing -/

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

/-- Compare the two ways of moving the coefficient a out of the first
variable, before and after substitution of F. -/
def lineatorTest (a : A) (m : M) :
    (family S.toFunctor).obj (a ⊙ₗ F.obj m) ≅ (family S.toFunctor).obj (F.obj (a ⊙ₗ m)) :=
  NatIso.ofComponents (fun b =>
    (S.balance b a (F.obj m)).symm ≪≫ ((T.transportBalance e).balance b a m)) (by
      intro b c f
      let R := T.transportBalance e
      have p := S.naturality f (𝟙 a) (𝟙 (F.obj m))
      have q := R.naturality f (𝟙 a) (𝟙 m)
      simp only [actionHom_id,id_actionHomLeft] at p q
      change S.toFunctor.map (f ×ₘ 𝟙 (a ⊙ₗ F.obj m)) ≫ (S.balance c a (F.obj m)).inv ≫ (R.balance c a m).hom =
        ((S.balance b a (F.obj m)).inv ≫ (R.balance b a m).hom) ≫ S.toFunctor.map (f ×ₘ 𝟙 (F.obj (a ⊙ₗ m)))
      apply (cancel_epi (S.balance b a (F.obj m)).hom).mp
      rw [← Category.assoc,← p,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,
        Iso.hom_inv_id_assoc]
      change S.toFunctor.map ((f ⊙ᵣₘ 𝟙 a) ×ₘ F.map (𝟙 m)) ≫ _ =
        _ ≫ S.toFunctor.map (f ×ₘ F.map (𝟙 (a ⊙ₗ m))) at q
      rw [F.map_id,F.map_id] at q
      exact q)

variable [(family S.toFunctor).Full] [(family S.toFunctor).Faithful]

def liftedLineator (a : A) (m : M) : a ⊙ₗ F.obj m ≅ F.obj (a ⊙ₗ m) :=
  (family S.toFunctor).preimageIso (S.lineatorTest T F e a m)

@[reassoc] theorem liftedLineator_comm (b : B) (a : A) (m : M) :
    (S.balance b a (F.obj m)).hom ≫ S.toFunctor.map (𝟙 b ×ₘ (S.liftedLineator T F e a m).hom) =
      ((T.transportBalance e).balance b a m).hom := by
  change _ ≫ ((family S.toFunctor).map _).app b = _
  unfold liftedLineator
  simp only [Functor.preimageIso,Functor.map_preimage]
  exact Iso.hom_inv_id_assoc _ _
end CatLib.BalancedBifunctor
