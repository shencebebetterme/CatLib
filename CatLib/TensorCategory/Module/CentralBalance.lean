/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:35:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneFunctor
public import CatLib.TensorCategory.Module.CentralFamilies
public import CatLib.CategoryTheory.Monoidal.CenterOpposite

/-! # Moving a central object through a balancing

Moving a central object and then balancing is equivalent to first
balancing and then moving the object. This follows from associativity
of the balancing and its naturality in the inverse half-braiding.
-/

@[expose] public section
namespace CatLib.BalancedBifunctor
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C M N P : Type*} [Category* C] [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (B : BalancedBifunctor C M N P)

@[reassoc] theorem central_balance (m : M) (Z : Center C) (x : C) (n : N) :
    B.toFunctor.map ((centralActionIso ((CenterOpposite.functor C).obj Z) (mop x) m).hom ×ₘ 𝟙 n) ≫
      (B.balance (m ⊙ᵣ Z.1) x n).hom ≫ (B.balance m Z.1 (x ⊙ₗ n)).hom =
    (B.balance (m ⊙ᵣ x) Z.1 n).hom ≫ (B.balance m x (Z.1 ⊙ₗ n)).hom ≫
      B.toFunctor.map (𝟙 m ×ₘ (centralActionIso Z x n).inv) := by
  let f := (Z.2.β x).inv
  have w := B.naturality (𝟙 m) f (𝟙 n)
  rw [MonoidalRightAction.id_actionHom, actionHom_id] at w
  let : IsIso ((αᵣ m x Z.1).hom ×ₘ 𝟙 n) := ((αᵣ m x Z.1).prod (Iso.refl n)).isIso_hom
  apply (cancel_epi (B.toFunctor.map ((αᵣ m x Z.1).hom ×ₘ 𝟙 n))).mp
  rw [reassoc_of% B.associativity, ← B.toFunctor.map_comp_assoc, ← B.toFunctor.map_comp]
  have a : ((αᵣ m x Z.1).hom ×ₘ 𝟙 n) ≫
      ((centralActionIso ((CenterOpposite.functor C).obj Z) (mop x) m).hom ×ₘ 𝟙 n) =
      (m ⊴ᵣ f ×ₘ 𝟙 n) ≫ ((αᵣ m Z.1 x).hom ×ₘ 𝟙 n) := by
    apply CategoryTheory.Prod.hom_ext
    · change (αᵣ m x Z.1).hom ≫ (αᵣ m x Z.1).inv ≫ _ = _
      rw [Iso.hom_inv_id_assoc]
      rfl
    · rfl
  have b : (𝟙 m ×ₘ (αₗ x Z.1 n).hom) ≫ (𝟙 m ×ₘ (centralActionIso Z x n).inv) =
      (𝟙 m ×ₘ f ⊵ₗ n) ≫ (𝟙 m ×ₘ (αₗ Z.1 x n).hom) := by
    apply CategoryTheory.Prod.hom_ext
    · rfl
    · change (αₗ x Z.1 n).hom ≫ ((_ ≫ _) ≫ _) = _
      rw [assoc, Iso.hom_inv_id_assoc]
      rfl
  rw [a, b, B.toFunctor.map_comp, B.toFunctor.map_comp, assoc, B.associativity, reassoc_of% w]

end CatLib.BalancedBifunctor
