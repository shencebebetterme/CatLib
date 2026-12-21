/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:28:32 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.ProjectivePairing
public import CatLib.CategoryTheory.Abelian.ProjectiveYoneda
public import CatLib.TensorCategory.Distinguished.DoubleLeftDual
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The Radford comparison from the two tensor adjunctions (EGNO 7.19.1)

The two ways of sliding an argument past the pairing at the unit represent
the same functor on projectives. This is the projective Hom version of
applying double duality to (7.55). Keeping the four duality pairings explicit
allows the comparison to be tested on tensor products without choosing a
strict model of the category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
  {D : C}

namespace Pairing
variable (t : Pairing k D)
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual

/-- Evaluate the pairing on a projective after tensoring on its left. -/
abbrev formOnLeft (L P : C) [Projective P] :=
  letI := projective_tensor_left L P
  t.form (L ⊗ P)

/-- Evaluate the pairing on a projective after tensoring on its right. -/
abbrev formOnRight (P R : C) [Projective P] :=
  letI := projective_tensor_right P R
  t.form (P ⊗ R)

section
variable (X L R U V : C) [ExactPairing L X] [ExactPairing X R]
    [ExactPairing U L] [ExactPairing R V] (P : C) [Projective P]

/-- Put the dual to the left of the projective test object. -/
def leftForm : (P ⟶ U ⊗ D) ≃ₗ[k] Module.Dual k (X ⟶ P) :=
  (tensorLeftHomLinearEquiv k P U L D).symm ≪≫ₗ t.formOnLeft L P ≪≫ₗ
    ((Linear.homCongr k (ρ_ X).symm (Iso.refl P)) ≪≫ₗ
      tensorLeftHomLinearEquiv k (𝟙_ C) L X P).dualMap

/-- Put the dual to its right. -/
def rightForm : (P ⟶ D ⊗ V) ≃ₗ[k] Module.Dual k (X ⟶ P) :=
  (tensorRightHomLinearEquiv k P R V D).symm ≪≫ₗ t.formOnRight P R ≪≫ₗ
    ((Linear.homCongr k (λ_ X).symm (Iso.refl P)) ≪≫ₗ
      tensorRightHomLinearEquiv k (𝟙_ C) X R P).dualMap

theorem leftForm_apply (g : P ⟶ U ⊗ D) (a : X ⟶ P) :
    t.leftForm X L U P g a =
      t.formOnLeft L P ((tensorLeftHomEquiv P U L D).symm g) (η_ L X ≫ L ◁ a) := by
  change t.formOnLeft L P ((tensorLeftHomEquiv P U L D).symm g)
    (tensorLeftHomEquiv (𝟙_ C) L X P (((ρ_ X).hom ≫ a) ≫ 𝟙 _)) = _
  congr 1
  dsimp [tensorLeftHomEquiv]
  monoidal

theorem rightForm_apply (g : P ⟶ D ⊗ V) (a : X ⟶ P) :
    t.rightForm X R V P g a =
      t.formOnRight P R ((tensorRightHomEquiv P R V D).symm g) (η_ X R ≫ a ▷ R) := by
  change t.formOnRight P R ((tensorRightHomEquiv P R V D).symm g)
    (tensorRightHomEquiv (𝟙_ C) X R P (((λ_ X).hom ≫ a) ≫ 𝟙 _)) = _
  congr 1
  dsimp [tensorRightHomEquiv]
  monoidal

theorem leftForm_natural {Q : C} [Projective Q] (f : P ⟶ Q) (g : Q ⟶ U ⊗ D) (a : X ⟶ P) :
    t.leftForm X L U P (f ≫ g) a = t.leftForm X L U Q g (a ≫ f) := by
  have := projective_tensor_left L P
  have := projective_tensor_left L Q
  rw [leftForm_apply, leftForm_apply, tensorLeftHomEquiv_symm_naturality,
    t.natural, Category.assoc, whiskerLeft_comp]

theorem rightForm_natural {Q : C} [Projective Q] (f : P ⟶ Q) (g : Q ⟶ D ⊗ V) (a : X ⟶ P) :
    t.rightForm X R V P (f ≫ g) a = t.rightForm X R V Q g (a ≫ f) := by
  have := projective_tensor_right P R
  have := projective_tensor_right Q R
  rw [rightForm_apply, rightForm_apply, tensorRightHomEquiv_symm_naturality,
    t.natural, Category.assoc, comp_whiskerRight]

include t in
theorem exists_crossing :
    ∃ i : U ⊗ D ≅ D ⊗ V, ∀ (P : C) [Projective P] (g : P ⟶ U ⊗ D),
      t.rightForm X R V P (g ≫ i.hom) = t.leftForm X L U P g := by
  let e (P : C) [Projective P] :=
    ((t.leftForm X L U P).trans (t.rightForm X R V P).symm).toEquiv
  have he (P : C) [Projective P] (g : P ⟶ U ⊗ D) :
      t.rightForm X R V P (e P g) = t.leftForm X L U P g := LinearEquiv.apply_symm_apply _ _
  have nat (P Q : C) [Projective P] [Projective Q] (f : P ⟶ Q) (g : Q ⟶ U ⊗ D) :
      e P (f ≫ g) = f ≫ e Q g := by
    apply (t.rightForm X R V P).injective
    rw [he]
    ext a
    rw [rightForm_natural, he, leftForm_natural]
  obtain ⟨i, hi⟩ := exists_iso_of_projective_yoneda e nat
  exact ⟨i, fun P _ g => (hi P g) ▸ he P g⟩

/-- The comparison between the two double duals for arbitrary compatible choices. -/
def crossing : U ⊗ D ≅ D ⊗ V := (t.exists_crossing X L R U V).choose

theorem crossing_eq (g : P ⟶ U ⊗ D) :
    t.rightForm X R V P (g ≫ (t.crossing X L R U V).hom) = t.leftForm X L U P g :=
  (t.exists_crossing X L R U V).choose_spec P g

end

/-- The natural comparison in twisted commutation form, with the distinguished object
on the right of the double left dual. -/
def component (X : C) : (doubleLeftDual C).obj X ⊗ D ≅ D ⊗ (doubleDual C).obj X :=
  t.crossing X (ᘁX : C) (Xᘁ : C) (ᘁ(ᘁX : C) : C) ((Xᘁ : C)ᘁ : C)

end Pairing
end CatLib.Radford
