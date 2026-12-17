/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:35:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligne
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-! # Interchanging the factors of a relative Deligne product

The balancing on the reversed product over the reversed tensor category
is the inverse of the original balancing. This gives an equivalence of
categories of balanced bifunctors in every target.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction
set_option backward.isDefEq.respectTransparency false
universe u v

variable {C M N P : Type*} [Category* C] [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]

namespace BalancedBifunctor

/-- Switch inputs and invert the balancing. -/
def flip (B : BalancedBifunctor C M N P) : BalancedBifunctor Cᴹᵒᵖ N M P where
  toFunctor := CategoryTheory.Prod.swap N M ⋙ B.toFunctor
  balance n x m := (B.balance m x.unmop n).symm
  naturality {n n' x x' m m'} f g h := by
    change B.toFunctor.map (h ×ₘ (g.unmop ⊙ₗₘ f)) ≫ (B.balance m' x'.unmop n').inv =
      (B.balance m x.unmop n).inv ≫ B.toFunctor.map ((h ⊙ᵣₘ g.unmop) ×ₘ f)
    apply (cancel_epi (B.balance m x.unmop n).hom).mp
    rw [← Category.assoc, ← B.naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  associativity n x y m := by
    let a := y.unmop
    let b := x.unmop
    change B.toFunctor.map (𝟙 m ×ₘ (αₗ a b n).hom) ≫ (B.balance m a (b ⊙ₗ n)).inv ≫
      (B.balance (m ⊙ᵣ a) b n).inv =
      (B.balance m (a ⊗ b) n).inv ≫ B.toFunctor.map ((αᵣ m a b).hom ×ₘ 𝟙 n)
    apply (cancel_epi (B.balance m (a ⊗ b) n).hom).mp
    rw [← Category.assoc, ← B.associativity]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  unit n m := by
    change (B.balance m (𝟙_ C) n).inv ≫ B.toFunctor.map ((ρᵣ[C] m).hom ×ₘ 𝟙 n) =
      B.toFunctor.map (𝟙 m ×ₘ (λₗ[C] n).hom)
    rw [← B.unit, Iso.inv_hom_id_assoc]

/-- Switch back from the reversed tensor category. -/
def unflip (B : BalancedBifunctor Cᴹᵒᵖ N M P) : BalancedBifunctor C M N P where
  toFunctor := CategoryTheory.Prod.swap M N ⋙ B.toFunctor
  balance m x n := (B.balance n (mop x) m).symm
  naturality f g h := B.flip.naturality f g.mop.mop h
  associativity m x y n := B.flip.associativity m (mop (mop x)) (mop (mop y)) n
  unit m n := B.flip.unit m n

/-- Balanced transformations are unchanged except for the order of inputs. -/
def flipMap {B D : BalancedBifunctor C M N P} (a : B ⟶ D) : B.flip ⟶ D.flip where
  hom := Functor.whiskerLeft (CategoryTheory.Prod.swap N M) a.hom
  comm n x m := by
    change (B.balance m x.unmop n).inv ≫ a.hom.app (m ⊙ᵣ x.unmop,n) =
      a.hom.app (m,x.unmop ⊙ₗ n) ≫ (D.balance m x.unmop n).inv
    apply (cancel_epi (B.balance m x.unmop n).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, a.comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end BalancedBifunctor

variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P]
    [Linear k M] [Linear k N] [Linear k P]

/-- Exchanging arguments preserves separate linearity and right exactness. -/
def flipBalanced : RightExactBalancedFunctor C M N P k ⥤ RightExactBalancedFunctor Cᴹᵒᵖ N M P k where
  obj B := ⟨B.obj.flip,B.property.2,B.property.1⟩
  map a := ObjectProperty.homMk (BalancedBifunctor.flipMap a.hom)

/-- The inverse equivalence of categories of exact balanced bifunctors. -/
def unflipBalanced : RightExactBalancedFunctor Cᴹᵒᵖ N M P k ⥤ RightExactBalancedFunctor C M N P k where
  obj B := ⟨B.obj.unflip,B.property.2,B.property.1⟩
  map a := ObjectProperty.homMk {
    hom := Functor.whiskerLeft (CategoryTheory.Prod.swap M N) a.hom.hom
    comm := fun m x n => (BalancedBifunctor.flipMap a.hom).comm m (mop (mop x)) n }

instance flipBalanced_isEquivalence :
    (flipBalanced (C := C) (M := M) (N := N) (P := P) (k := k)).IsEquivalence :=
  (CategoryTheory.Equivalence.mk _ unflipBalanced (Iso.refl _) (Iso.refl _)).isEquivalence_functor

/-- A universal balanced product is universal in the opposite order. -/
def RelativeDeligneTensorProduct.flip
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k) :
    RelativeDeligneTensorProduct.{v,u} (C := Cᴹᵒᵖ) (M := N) (N := M) (P := P) k where
  tensor := flipBalanced.obj T.tensor
  universal E _ _ _ := by
    let := T.universal E
    exact inferInstanceAs ((relativeDeligneRestriction E k T.tensor ⋙ flipBalanced).IsEquivalence)

end CatLib
