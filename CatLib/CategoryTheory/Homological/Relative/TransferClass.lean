/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:13:34 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.TensorExt
public import CatLib.CategoryTheory.Homological.Bar.PullClass

/-! # Tensor adjunctions on concrete representatives
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Augmented

variable {C E : Type*} [Category* C] [Category* E]
  [Preadditive C] [Preadditive E] (P : Augmented C)
  (k : Type*) [CommRing k] [Linear k C] [Linear k E]
  (L : C ⥤ E) [L.PreservesZeroMorphisms] {X : C} {Y : E}
  (e : ∀ Z : C, (L.obj Z ⟶ Y) ≃ₗ[k] (Z ⟶ X))
  (nat : ∀ ⦃Z Z' : C⦄ (f : Z ⟶ Z') (t : L.obj Z' ⟶ Y),
    e Z (L.map f ≫ t) = f ≫ e Z' t) (n : ℕ)

/-- Identify the two classes as soon as the Hom adjunction matches
the two cocycles. -/
theorem transfer_classOf (f : (P.map L).cocycles k Y n) (g : P.cocycles k X n)
    (h : e _ f.val = g.val) :
    P.transfer k L e nat n ((P.map L).classOf k Y n f) = P.classOf k X n g :=
  (P.transferClass_apply k L e nat n f).trans (congrArg _ (Subtype.ext h))

end Augmented

open MonoidalCategory

namespace Augmented

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]
  (P : Augmented C) (V V' : C) [ExactPairing V V'] (Y : C) (n : ℕ)

theorem rightTransfer_classOf (f : (P.map (tensorRight V)).cocycles k Y n)
    (g : P.cocycles k (Y ⊗ V') n)
    (h : tensorRightHomEquiv _ V V' Y f.val = g.val) :
    P.rightTransfer k V V' Y n ((P.map (tensorRight V)).classOf k Y n f) =
      P.classOf k (Y ⊗ V') n g := by
  unfold rightTransfer
  apply transfer_classOf
  exact h

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem targetTransfer_classOf {Y' : C} (e : Y ≅ Y') (f : P.cocycles k Y n)
    (g : P.cocycles k Y' n) (h : f.val ≫ e.hom = g.val) :
    P.targetTransfer k Y n e (P.classOf k Y n f) = P.classOf k Y' n g := by
  unfold targetTransfer
  apply transfer_classOf
  exact (congrArg (· ≫ e.hom) (id_comp _)).trans h

end Augmented

end CatLib
