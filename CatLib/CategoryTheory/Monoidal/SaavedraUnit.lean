/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:39:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReassociationUnit
public import CatLib.CategoryTheory.Monoidal.ReassociationFunctor

/-! # Two descriptions of a unit before choosing any unit

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
§§1–2. The associator is explicit. Full faithfulness on each side and a single
isomorphism `I ⊗ I ≅ I` correspond to two natural unit constraints satisfying
the triangle. Neither description assumes associativity of the multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] (A : TensorReassociation C)

/-- Exactly the coherence of a semimonoidal category, without a choice of unit. -/
class Coherent : Prop where
  iso (X Y Z : C) : IsIso (A.α X Y Z)
  pent (Z : C) : A.PentagonAt Z

attribute [instance] Coherent.iso

section
open MonoidalCategory

instance [MonoidalCategory C] : (ofMonoidal C).Coherent where
  iso X Y Z := inferInstanceAs (IsIso (α_ X Y Z).hom)
  pent Z W X Y := by
    simp only [right, left, ofMonoidal, tensorHom_id, id_tensorHom, pentagon]

end

/-- Kock 2.1. Cancellability is expressed by the two fully faithful functors. -/
structure Saavedra (I : C) where
  mul : A.tensor I I ≅ I
  left : (A.tensorLeft I).FullyFaithful
  right : (A.tensorRight I).FullyFaithful

/-- Kock 1.2 and 1.5. We take Kelly's single triangle as the axiom. -/
structure LR (I : C) where
  left : A.tensorLeft I ≅ 𝟭 C
  right : A.tensorRight I ≅ 𝟭 C
  triangle (X Y : C) : A.α X I Y ≫ A.left X (left.hom.app Y) = A.right (right.hom.app X) Y

variable {A} {I : C}
local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

@[ext] theorem Saavedra.ext {S T : A.Saavedra I} (h : S.mul = T.mul) : S = T := by
  cases S
  cases T
  exact Saavedra.mk.injEq .. |>.mpr ⟨h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

@[ext] theorem LR.ext {S T : A.LR I} (hl : S.left = T.left) (hr : S.right = T.right) :
    S = T := by
  cases S
  cases T
  exact LR.mk.injEq .. |>.mpr ⟨hl, hr⟩

/-- Kock 2.11. Even before imposing any coherence, the natural
isomorphisms suffice to supply a cancellable idempotent. -/
def Saavedra.ofUnitors (L : A.tensorLeft I ≅ 𝟭 C) (R : A.tensorRight I ≅ 𝟭 C) :
    A.Saavedra I where
  mul := L.app I
  left := (Functor.FullyFaithful.id _).ofIso L.symm
  right := (Functor.FullyFaithful.id _).ofIso R.symm

/-- Evaluate the left constraint on the unit. -/
def LR.toSaavedra (U : A.LR I) : A.Saavedra I := Saavedra.ofUnitors U.left U.right

variable [A.Coherent]

/-- The monoidal category obtained by equipping the given tensor with the LR unit. -/
@[instance_reducible] def LR.monoidal (U : A.LR I) : MonoidalCategory C where
  tensorObj := A.tensor
  whiskerLeft X _ _ f := X ◁ f
  whiskerRight f Y := f ▷ Y
  tensorHom f g := A.map f g
  tensorUnit := I
  associator X Y Z := asIso (A.α X Y Z)
  leftUnitor := U.left.app
  rightUnitor := U.right.app
  tensorHom_def f g := by
    change _ = A.map f (𝟙 _) ≫ A.map (𝟙 _) g
    rw [A.map_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id := A.map_id
  tensorHom_comp_tensorHom := A.map_comp
  whiskerLeft_id := A.map_id
  id_whiskerRight := A.map_id
  associator_naturality := A.naturality
  leftUnitor_naturality f := U.left.hom.naturality f
  rightUnitor_naturality f := U.right.hom.naturality f
  pentagon W X Y Z := Coherent.pent Z W X Y
  triangle := U.triangle

/-- The two constraints coincide on the unit. -/
theorem LR.self (U : A.LR I) : U.left.hom.app I = U.right.hom.app I := by
  let := U.monoidal
  exact MonoidalCategory.unitors_equal (C := C)

/-- Kelly's implication from the triangle to left compatibility. -/
@[reassoc] theorem LR.left_tensor (U : A.LR I) (X Y : C) :
    A.α I X Y ≫ U.left.hom.app (X ⊗ Y) = U.left.hom.app X ▷ Y := by
  let := U.monoidal
  exact MonoidalCategory.leftUnitor_tensor_hom'' X Y

/-- Kelly's implication from the triangle to right compatibility. -/
@[reassoc] theorem LR.right_tensor (U : A.LR I) (X Y : C) :
    U.right.hom.app (X ⊗ Y) = A.α X Y I ≫ X ◁ U.right.hom.app Y := by
  let := U.monoidal
  exact MonoidalCategory.rightUnitor_tensor_hom X Y

/-- Kock 2.10, converse to Kelly's observation. Only the specializations
of the two tensor identities at the unit are needed. -/
theorem triangle_of_unitors (L : A.tensorLeft I ≅ 𝟭 C) (R : A.tensorRight I ≅ 𝟭 C)
    (h : L.hom.app I = R.hom.app I)
    (hl : ∀ Y, A.α I I Y ≫ L.hom.app (I ⊗ Y) = L.hom.app I ▷ Y)
    (hr : ∀ X, R.hom.app (X ⊗ I) = A.α X I I ≫ X ◁ R.hom.app I)
    (X Y : C) : A.α X I Y ≫ X ◁ L.hom.app Y = R.hom.app X ▷ Y := by
  refine A.triangle_of_contractions (L.hom.app I) (L.hom.app Y) (R.app X)
    (Coherent.pent Y) ?_ ?_
  · have hh : I ◁ L.hom.app Y = L.hom.app (I ⊗ Y) :=
      (cancel_mono (L.hom.app Y)).mp (L.hom.naturality (L.hom.app Y))
    rw [hh, hl]
  · have hh : R.hom.app X ▷ I = R.hom.app (X ⊗ I) :=
      (cancel_mono (R.hom.app X)).mp (R.hom.naturality (R.hom.app X))
    change _ = R.hom.app X ▷ I
    rw [hh, hr, h]

/-- Kock 2.5–2.6. Recover both constraints by cancellation. -/
def Saavedra.toLR (S : A.Saavedra I) : A.LR I where
  left := NatIso.ofComponents (A.unitLeft Coherent.iso S.mul S.left)
    (A.unitLeft_naturality Coherent.iso S.mul S.left)
  right := NatIso.ofComponents (A.unitRight Coherent.iso S.mul S.right)
    (A.unitRight_naturality Coherent.iso S.mul S.right)
  triangle := A.unit_triangle Coherent.iso Coherent.pent S.mul S.left S.right

@[simp] theorem Saavedra.toLR_toSaavedra (S : A.Saavedra I) : S.toLR.toSaavedra = S :=
  Saavedra.ext (A.unitLeft_self Coherent.iso Coherent.pent S.mul S.left S.right)

@[simp] theorem LR.toSaavedra_toLR (U : A.LR I) : U.toSaavedra.toLR = U := by
  apply LR.ext
  · apply Iso.ext
    apply NatTrans.ext
    funext X
    apply U.toSaavedra.left.map_injective
    apply (cancel_epi (A.α I I X)).mp
    exact (A.unitLeft_eq Coherent.iso U.toSaavedra.mul U.toSaavedra.left X).trans
      ((congrArg (fun f => f ▷ X) U.self).trans (U.triangle I X).symm)
  · apply Iso.ext
    apply NatTrans.ext
    funext X
    apply U.toSaavedra.right.map_injective
    exact (A.unitRight_eq Coherent.iso U.toSaavedra.mul U.toSaavedra.right X).trans
      (U.triangle X I)

variable (A I) in
/-- Kock 2.9. The two structures on any given object correspond bijectively. -/
def unitEquiv : A.LR I ≃ A.Saavedra I where
  toFun := LR.toSaavedra
  invFun := Saavedra.toLR
  left_inv := LR.toSaavedra_toLR
  right_inv := Saavedra.toLR_toSaavedra

/-- Kock 2.12. The value of the left constraint at the unit suffices. -/
theorem LR.ext_left {S T : A.LR I} (h : S.left.hom.app I = T.left.hom.app I) : S = T :=
  (A.unitEquiv I).injective (Saavedra.ext (Iso.ext h))

/-- Kock 2.12. The value of the right constraint at the unit suffices. -/
theorem LR.ext_right {S T : A.LR I} (h : S.right.hom.app I = T.right.hom.app I) : S = T :=
  LR.ext_left (S.self.trans (h.trans T.self.symm))

end CatLib.TensorReassociation
