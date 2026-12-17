/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:20:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedCentralTranslations
public import CatLib.TensorCategory.Module.BimoduleTensorTarget

/-! # Isomorphisms of balanced pairings with outer actions

A balanced isomorphism `B(m,n) ≅ B'(m,n)` is linear if it commutes
with the action of `C` at the left end and `E` at the right end.
These conditions ensure compatibility with every central crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u v

variable {C D E M N X : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C X] [MonoidalRightAction E X]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E X]

namespace BalancedBifunctor
variable {B B' B'' : BalancedBifunctor D M N X} (b : B.OuterActions C E)
    (b' : B'.OuterActions C E) (i : B ≅ B')

/-- A balanced natural isomorphism respecting both outer actions. -/
structure IsLinearIso : Prop where
  left (A : C) (m : M) (n : N) :
    (b.leftIso A m n).hom ≫ i.hom.hom.app (A ⊙ₗ m,n) =
      A ⊴ₗ i.hom.hom.app (m,n) ≫ (b'.leftIso A m n).hom
  right (A : E) (m : M) (n : N) :
    (b.rightIso m n A).hom ≫ i.hom.hom.app (m,n ⊙ᵣ A) =
      i.hom.hom.app (m,n) ⊵ᵣ A ≫ (b'.rightIso m n A).hom

/-- Every identity is linear. -/
theorem IsLinearIso.refl : IsLinearIso b b (Iso.refl _) := by
  constructor <;> intro A m n
  · change _ ≫ 𝟙 _ = A ⊴ₗ 𝟙 _ ≫ _
    simp
  · change _ ≫ 𝟙 _ = 𝟙 _ ⊵ᵣ A ≫ _
    simp

variable {b b' i} {b'' : B''.OuterActions C E} {j : B' ≅ B''}

/-- Reverse both squares. -/
theorem IsLinearIso.symm (h : IsLinearIso b b' i) : IsLinearIso b' b i.symm := by
  let e := forget.mapIso i
  constructor
  · intro A m n
    change _ ≫ e.inv.app _ = A ⊴ₗ e.inv.app _ ≫ _
    apply (cancel_mono (e.hom.app (A ⊙ₗ m,n))).mp
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc]
    erw [h.left, ← MonoidalLeftAction.actionHomRight_comp_assoc, e.inv_hom_id_app]
    simp
  · intro A m n
    change _ ≫ e.inv.app _ = e.inv.app _ ⊵ᵣ A ≫ _
    apply (cancel_mono (e.hom.app (m,n ⊙ᵣ A))).mp
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc]
    erw [h.right, ← MonoidalRightAction.comp_actionHomLeft_assoc, e.inv_hom_id_app]
    simp

/-- Compose linear balanced isomorphisms. -/
theorem IsLinearIso.trans (h : IsLinearIso b b' i) (k : IsLinearIso b' b'' j) :
    IsLinearIso b b'' (i ≪≫ j) := by
  constructor
  · intro A m n
    change _ ≫ i.hom.hom.app _ ≫ j.hom.hom.app _ = A ⊴ₗ (i.hom.hom.app _ ≫ j.hom.hom.app _) ≫ _
    rw [← Category.assoc, h.left, Category.assoc, k.left, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
  · intro A m n
    change _ ≫ i.hom.hom.app _ ≫ j.hom.hom.app _ = (i.hom.hom.app _ ≫ j.hom.hom.app _) ⊵ᵣ A ≫ _
    rw [← Category.assoc, h.right, Category.assoc, k.right, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc]

/-- Sliding `Z` past both factors commutes with a linear balanced isomorphism. -/
theorem IsLinearIso.central (h : IsLinearIso b b' i)
    {F : Center C ⥤ Center D} [F.Monoidal] {G : Center D ⥤ Center E} [G.Monoidal]
    (e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison N (G ⋙ CenterOpposite.functor E))
    (Z : Center C) (m : M) (n : N) :
    (b.centralIso e d Z m n).hom ≫ i.hom.hom.app (m,n) ⊵ᵣ (G.obj (F.obj Z)).1 =
      Z.1 ⊴ₗ i.hom.hom.app (m,n) ≫ (b'.centralIso e d Z m n).hom := by
  apply (cancel_mono (b'.rightIso m n (G.obj (F.obj Z)).1).hom).mp
  erw [Category.assoc, ← h.right, ← Category.assoc, b.centralIso_right,
    Category.assoc, i.hom.contract_naturality (F.obj Z).1 (e.iso Z m).hom (d.iso (F.obj Z) n).hom,
    ← Category.assoc, h.left,
    Category.assoc, Category.assoc, b'.centralIso_right]

end BalancedBifunctor

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian X]
    [Linear k M] [Linear k N] [Linear k X]
    (T U : BimoduleTensorProduct.{v,u} k C D E M N X)

/-- Two binary products on fixed pieces agree up to a balanced bimodule isomorphism. -/
def IsEquivalent : Prop := ∃ i : T.tensor.obj ≅ U.tensor.obj,
  BalancedBifunctor.IsLinearIso T.outer U.outer i

variable (k C D E M N X) in
/-- The equivalence relation on products fixes the two inputs and the target. -/
def isomorphism :
    Setoid (BimoduleTensorProduct.{v,u} k C D E M N X) where
  r := IsEquivalent
  iseqv := ⟨fun T => ⟨_, .refl T.outer⟩,
    fun ⟨_, h⟩ => ⟨_, h.symm⟩, fun ⟨_,h⟩ ⟨_,g⟩ => ⟨_,h.trans g⟩⟩

end BimoduleTensorProduct
end CatLib
