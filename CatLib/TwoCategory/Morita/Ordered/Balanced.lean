/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:14:25 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Watts
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Balanced products and biequivalences for ordered module categories

Both balancing maps have the same source and target in a thin category.
The quotient is therefore the identity on the ordinary product, with
its induced outer actions. We exhibit the coequalizer in the ambient
category, without assuming it has arbitrary colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {X Y Z W : Type*} [PartialOrder X] [PartialOrder Y] [PartialOrder Z] [PartialOrder W]
    {a b c d : P}

variable {S : Gray.Algebra (gray P) ⟨a⟩} {T : Gray.Algebra (gray P) ⟨b⟩}
    {U : Gray.Algebra (gray P) ⟨c⟩} {V : Gray.Algebra (gray P) ⟨d⟩}

open CategoryTheory.Limits

/-- Use the right middle action. -/
def balanceRight (x : Bimodule S T) (y : Bimodule T U) :
    (y.val * b) * x.val ⟶ y.val * x.val :=
  homOfLE (mul_le_mul' y.property.2.le le_rfl)

/-- Reassociate and use the left middle action. -/
def balanceLeft (x : Bimodule S T) (y : Bimodule T U) :
    (y.val * b) * x.val ⟶ y.val * x.val :=
  homOfLE (by rw [mul_assoc, x.property.1])

/-- The relative product with its universal balanced projection. -/
def balancing (x : Bimodule S T) (y : Bimodule T U) :
    Cofork (balanceRight x y) (balanceLeft x y) :=
  Cofork.ofπ (𝟙 (relative x y).val) (Subsingleton.elim _ _)

/-- Universal property of relative tensor product, including uniqueness. -/
def relativeIsColimit (x : Bimodule S T) (y : Bimodule T U) :
    IsColimit (balancing x y) :=
  Cofork.IsColimit.mk _ (fun s => s.π) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

local instance orderedThin : Quiver.IsThin (LocallyDiscrete X) := fun _ _ =>
  ⟨fun _ _ => Discrete.ext (Subsingleton.elim _ _)⟩

/-- Passage to locally discrete bicategories on the level of functors. -/
def liftMap (f : X →o Y) : LocallyDiscrete X ⥤ᵖ LocallyDiscrete Y where
  obj x := ⟨f x.as⟩
  map g := ⟨homOfLE (f.monotone (leOfHom g.as))⟩
  map₂ _ := eqToHom (Subsingleton.elim _ _)
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId _ := eqToIso (Subsingleton.elim _ _)
  mapComp _ _ := eqToIso (Subsingleton.elim _ _)
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

/-- An order isomorphism induces a local equivalence on discrete hom
categories and is surjective on objects. -/
def liftEquivalence (e : X ≃o Y) : Biequivalence (LocallyDiscrete X) (LocallyDiscrete Y) where
  functor := liftMap (⟨e, e.monotone⟩ : X →o Y)
  isBiequivalence := {
    onObjects := fun y => by
      refine ⟨⟨e.symm y.as⟩, ?_⟩
      have h : (liftMap (⟨e, e.monotone⟩ : X →o Y)).obj ⟨e.symm y.as⟩ = y :=
        LocallyDiscrete.ext (e.apply_symm_apply y.as)
      rw [h]
      exact ⟨Bicategory.Equivalence.id y⟩
    onHom := fun x y => {
      faithful := ⟨fun {_ _ _ _} _ => Subsingleton.elim _ _⟩
      full := ⟨fun {u v} _ => ⟨eqToHom (Subsingleton.elim u v), Subsingleton.elim _ _⟩⟩
      essSurj := ⟨fun g => ⟨⟨homOfLE (e.le_iff_le.mp (leOfHom g.as))⟩,
        ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩ } }

/-- Higher Eilenberg–Watts as a biequivalence of the ordered hom 2-categories. -/
def wattsBiequivalence (S : Gray.Algebra (gray P) ⟨a⟩) (T : Gray.Algebra (gray P) ⟨b⟩) :
    Biequivalence (LocallyDiscrete ((modules S).Maps (modules T)))
      (LocallyDiscrete (Bimodule S T)) :=
  liftEquivalence (eilenbergWatts S T)

end CatLib.TwoCategory.Gray.Ordered
