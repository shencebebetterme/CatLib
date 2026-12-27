/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:35:49 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndTensorExact
public import CatLib.TensorCategory.Module.CentralBalance

/-! # Balancing the middle central translations

The balancing of a bimodule product gives an isomorphism between the
actions of a central object on either input. This comparison already
respects balancing on the input categories.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)

local notation "U" => mopFunctor M.endCat ⋙ M.toRightExact
local notation "V" => mopFunctor N.endCat ⋙ N.toRightExact
local notation "J" => endTensor T
local notation "B" => T.tensor.obj.toFunctor
local notation "S" => T.toRelativeDeligneTensorProduct
local notation "W" => T.tensor.obj
local notation "X" Z:max => (M.centerRight.obj Z).1
local notation "Y" Z:max => (N.centerLeft.obj Z).1
local notation "F" Z:max => (forgetRight M M).obj ((U).obj Z)
local notation "G" Z:max => (forgetLeft N N).obj ((V).obj Z)

def middleExterior (Z : Center D) :
    ((S).mapExterior (F (X Z)) (G (𝟙_ _))).obj ≅
      ((S).mapExterior (F (𝟙_ _)) (G (Y Z))).obj := by
  refine BalancedBifunctor.isoMk
    (NatIso.ofComponents (fun q => (W).balance q.1 Z.1 q.2) ?_) ?_
  · rintro ⟨m,n⟩ ⟨m',n'⟩ ⟨f,g⟩
    have h := (W).naturality f (𝟙 Z.1) g
    rw [MonoidalRightAction.actionHom_id, id_actionHom] at h
    exact h
  intro m x n
  rw [RelativeDeligneTensorProduct.mapExterior_balance,
    RelativeDeligneTensorProduct.mapExterior_balance]
  have f : Functor.OplaxLeftLinear.δₗ (F (𝟙_ _)).obj.toFunctor (mop x) m =
      𝟙 (m ⊙ᵣ x) := by
    change 𝟙 _ ≫ 𝟙 _ = _
    rw [id_comp]
    rfl
  have g : Functor.LaxLeftLinear.μₗ (G (𝟙_ _)).obj.toFunctor x n = 𝟙 (x ⊙ₗ n) := rfl
  rw [f, g]
  change ((B).map (_ ×ₘ 𝟙 n) ≫ _ ≫ (B).map (𝟙 (m ⊙ᵣ Z.1, x ⊙ₗ n))) ≫ _ =
    _ ≫ (B).map (𝟙 (m ⊙ᵣ x, Z.1 ⊙ₗ n)) ≫ _ ≫ _
  simp only [CategoryTheory.Functor.map_id,
    comp_id, id_comp, assoc]
  exact (W).central_balance m Z x n

open Functor.LaxLeftLinear Functor.OplaxLeftLinear
variable (Z : Center D)
local notation "d" => tensorMapSquare T T ((U).obj (X Z)) ((V).obj (𝟙_ _))
local notation "e" => tensorMapSquare T T ((U).obj (𝟙_ _)) ((V).obj (Y Z))


/-- The balancing itself is compatible with both outer lineators. -/
def middleSquare :
    TensorSquare T T ((U).obj (𝟙_ _)) ((V).obj (Y Z))
      (tensorMap T T ((U).obj (X Z)) ((V).obj (𝟙_ _))) where
  app m n := (d).app m n ≪≫ (W).balance m Z.1 n
  naturality {m m' n n'} f g := by
    simp only [Iso.trans_hom, assoc]
    erw [reassoc_of% (d).naturality]
    exact congrArg (_ ≫ ·) ((middleExterior T Z).hom.hom.naturality (f ×ₘ g))
  left A m n := by
    simp only [Iso.trans_hom, MonoidalLeftAction.actionHomRight_comp, assoc]
    erw [reassoc_of% (d).left]
    refine congrArg (_ ≫ ·) ?_
    change _ = _ ≫ _ ≫ (B).map (𝟙 (A ⊙ₗ m, Z.1 ⊙ₗ n))
    rw [(B).map_id, comp_id]
    exact T.outer.balance_left A m Z.1 n
  right a m n := by
    simp only [Iso.trans_hom, MonoidalRightAction.comp_actionHomLeft, assoc]
    erw [reassoc_of% (d).right]
    refine congrArg (_ ≫ ·) ?_
    let R := MonoidalRightAction.actionRight N.carrier a
    have h : μₗ ((V).obj (𝟙_ _)).obj.toFunctor (mop a) n = 𝟙 (n ⊙ᵣ a) := by
      change 𝟙 _ ≫ 𝟙 _ = _
      rw [id_comp]
      rfl
    erw [h]
    change _ ≫ (B).map (𝟙 (m ⊙ᵣ Z.1,n ⊙ᵣ a)) ≫ _ =
      _ ≫ _ ≫ (B).map (𝟙 m ×ₘ δₗ R Z.1 n)
    rw [(B).map_id, id_comp]
    have w := T.outer.balance_right m Z.1 n a
    apply (cancel_mono ((W).second m |>.map (μₗ R Z.1 n))).mp
    erw [assoc, w, assoc, assoc]
    change _ = _ ≫ _ ≫ ((W).second m).map (δₗ R Z.1 n) ≫ ((W).second m).map (μₗ R Z.1 n)
    rw [← CategoryTheory.Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ,
      CategoryTheory.Functor.map_id, comp_id]
    rfl

local notation "I₁" => (S).mapModuleFunctorsIso (S) (F (X Z)) (G (𝟙_ _))
local notation "I₂" => (S).mapModuleFunctorsIso (S) (F (𝟙_ _)) (G (Y Z))
local notation "j₁" => tensorMap T T ((U).obj (X Z)) ((V).obj (𝟙_ _))
local notation "j₂" => tensorMap T T ((U).obj (𝟙_ _)) ((V).obj (Y Z))

/-- Descend the comparison of the two exterior balanced functors. -/
def middleUnderlying : (j₁).obj.toFunctor ≅ (j₂).obj.toFunctor :=
  (S).isoOfRestriction ⟨_, (j₁).property⟩ ⟨_, (j₂).property⟩
    ((I₁) ≪≫ middleExterior T Z ≪≫ (I₂).symm)

theorem middleUnderlying_app (m : M.carrier) (n : N.carrier) :
    (middleUnderlying T Z).hom.app ((B).obj (m,n)) ≫ ((e).app m n).hom =
    ((middleSquare T Z).app m n).hom := by
  rw [middleUnderlying, RelativeDeligneTensorProduct.isoOfRestriction_app]
  change (((d).app m n).hom ≫ ((W).balance m Z.1 n).hom ≫ ((e).app m n).inv) ≫
    ((e).app m n).hom = _
  rw [assoc, assoc, Iso.inv_hom_id, comp_id]
  rfl

/-- The two middle translations agree on the product, including both
outer bimodule lineators. -/
def middleExchange : (J).obj (X Z, 𝟙_ _) ≅ (J).obj (𝟙_ _, Y Z) := by
  let a := (middleSquare T Z).iso (e) (middleUnderlying T Z) (middleUnderlying_app T Z)
  exact P.liftEndIso (((rightExactBimoduleFunctor k C E P.carrier P.carrier).ι).mapIso a)

@[reassoc] theorem middleExchange_app (m : M.carrier) (n : N.carrier) :
    (P.eval ((B).obj (m,n))).map (middleExchange T Z).hom ≫ (endTensorApp T (𝟙_ _) (Y Z) m n).hom =
      (endTensorApp T (X Z) (𝟙_ _) m n).hom ≫ ((W).balance m Z.1 n).hom :=
  middleUnderlying_app T Z m n

end CatLib.FiniteBimoduleCategory
