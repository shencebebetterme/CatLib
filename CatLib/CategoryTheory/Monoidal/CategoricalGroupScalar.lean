/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:58:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.Unit
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Skeletal

/-!
# Scalars in a skeletal categorical group

In the proof of EGNO 2.11.5 the coefficient of an endomorphism is obtained by
tensoring on the right by an inverse object. Equivalently, the map from coefficients
to endomorphisms is right tensoring followed by the left unitor. This description
is independent of choices of inverse objects and works without strict unitors.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsCategoricalGroup
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The group of coefficients is commutative by the interchange law. -/
instance unitAutCommGroup : CommGroup (Aut (𝟙_ C)) where
  mul_comm a b := by
    apply Aut.ext
    apply Iso.ext
    exact tensorUnit_comp_comm b.asIso.hom a.asIso.hom

variable (h : IsCategoricalGroup C) (s : Skeletal C) {X Y Z W : C}

/-- Right tensoring identifies the coefficients with the automorphisms of any object. -/
def autEquiv (X : C) : Aut (𝟙_ C) ≃* Aut X :=
  have := (h.invertible X).isEquivalence_tensorRight
  ((Functor.FullyFaithful.ofFullyFaithful (tensorRight X)).autMulEquivOfFullyFaithful
    (𝟙_ C)).trans (Aut.autMulEquivOfIso (λ_ X))

/-- Left tensoring, expressed in the coordinates supplied by right tensoring. -/
def action (X : C) : MulAut (Aut (𝟙_ C)) :=
  have := (h.invertible X).isEquivalence_tensorLeft
  ((Functor.FullyFaithful.ofFullyFaithful (tensorLeft X)).autMulEquivOfFullyFaithful
    (𝟙_ C)).trans (h.autEquiv (X ⊗ 𝟙_ C)).symm

/-- On any nonempty hom set of a skeletal categorical group one can use the
unit automorphisms as coordinates. The forward map only needs the endpoint equality. -/
def homEquiv (p : X = Y) : Aut (𝟙_ C) ≃ (X ⟶ Y) := by
  subst Y
  letI := h.groupoid
  letI := Groupoid.ofIsGroupoid (C := C)
  exact (h.autEquiv X).toEquiv.trans (Aut.isoEquiv.trans (Groupoid.isoEquivHom X X))

theorem homEquiv_apply (X : C) (a : Aut (𝟙_ C)) :
    h.homEquiv (rfl : X = X) a = (λ_ X).inv ≫ a.asIso.hom ▷ X ≫ (λ_ X).hom := rfl

include h s in
/-- Every morphism in a skeletal groupoid has equal source and target. -/
theorem obj_eq (f : X ⟶ Y) : X = Y :=
  have := h.groupoid
  s ⟨asIso f⟩

/-- The scalar of an arrow, including one whose endpoints are not definitionally equal. -/
def scalar (f : X ⟶ Y) : Aut (𝟙_ C) :=
  (h.homEquiv (h.obj_eq s f)).symm f

@[simp] theorem scalar_homEquiv (p : X = Y) (a : Aut (𝟙_ C)) :
    h.scalar s (h.homEquiv p a) = a := (h.homEquiv p).symm_apply_apply a

@[simp] theorem homEquiv_scalar (p : X = Y) (f : X ⟶ Y) :
    h.homEquiv p (h.scalar s f) = f := (h.homEquiv p).apply_symm_apply f

theorem scalar_injective : Function.Injective (h.scalar s (X := X) (Y := Y)) := by
  intro f g e
  simpa only [homEquiv_scalar] using congrArg (h.homEquiv (h.obj_eq s f)) e

@[simp] theorem scalar_id (X : C) : h.scalar s (𝟙 X) = 1 := by
  apply (h.homEquiv (rfl : X = X)).injective
  rw [homEquiv_scalar, homEquiv_apply]
  change 𝟙 X = (λ_ X).inv ≫ 𝟙 (𝟙_ C) ▷ X ≫ (λ_ X).hom
  simp

@[simp] theorem scalar_eqToHom (p : X = Y) : h.scalar s (eqToHom p) = 1 := by
  subst Y
  exact h.scalar_id s X

@[simp] theorem scalar_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    h.scalar s (f ≫ g) = h.scalar s f * h.scalar s g := by
  have := h.obj_eq s f
  have := h.obj_eq s g
  subst Z Y
  apply (h.homEquiv (rfl : X = X)).injective
  rw [homEquiv_scalar, mul_comm]
  change f ≫ g = (h.autEquiv X (h.scalar s g * h.scalar s f)).asIso.hom
  rw [map_mul]
  exact congrArg₂ (· ≫ ·) (h.homEquiv_scalar s rfl f).symm (h.homEquiv_scalar s rfl g).symm

@[simp] theorem scalar_iso_inv (i : X ≅ Y) :
    h.scalar s i.inv = (h.scalar s i.hom)⁻¹ := by
  apply mul_left_cancel (a := h.scalar s i.hom)
  rw [← scalar_comp, Iso.hom_inv_id, scalar_id, mul_inv_cancel]

/-- A commuting square with identical vertical arrows identifies the two scalars. -/
theorem scalar_eq_of_comm {f : X ⟶ X} {g : Y ⟶ Y} (i : X ⟶ Y) (w : f ≫ i = i ≫ g) :
    h.scalar s f = h.scalar s g := by
  have e := congrArg (h.scalar s) w
  rw [scalar_comp, scalar_comp, mul_comm (h.scalar s i)] at e
  exact mul_right_cancel e

theorem scalar_conj (i : X ≅ Y) (f : Y ⟶ Y) :
    h.scalar s (i.hom ≫ f ≫ i.inv) = h.scalar s f :=
  h.scalar_eq_of_comm s i.hom (by simp)

/-- In the chosen coordinates, the standard action of a scalar on any object
has the prescribed coefficient. -/
theorem scalar_unit_whiskerRight (a : Aut (𝟙_ C)) (X : C) :
    h.scalar s (a.asIso.hom ▷ X) = a := by
  have e := h.scalar_homEquiv s (rfl : X = X) a
  rw [homEquiv_apply] at e
  exact (h.scalar_conj s (λ_ X).symm (a.asIso.hom ▷ X)).symm.trans e

@[simp] theorem scalar_aut (a : Aut (𝟙_ C)) : h.scalar s a.asIso.hom = a := by
  exact (h.scalar_eq_of_comm s (ρ_ (𝟙_ C)).hom (rightUnitor_naturality a.asIso.hom)).symm.trans
    (h.scalar_unit_whiskerRight s a _)

/-- The automorphism of the coefficient group induced by left tensoring. -/
theorem action_apply (X : C) (a : Aut (𝟙_ C)) :
    h.action X a = h.scalar s (X ◁ a.asIso.hom) := by
  apply (h.homEquiv (rfl : X ⊗ 𝟙_ C = X ⊗ 𝟙_ C)).injective
  rw [homEquiv_scalar]
  change (h.autEquiv _ ((h.autEquiv _).symm _)).asIso.hom = _
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Right tensoring does not change coefficients, by naturality of the associator. -/
@[simp] theorem scalar_whiskerRight (f : X ⟶ Y) (Z : C) :
    h.scalar s (f ▷ Z) = h.scalar s f := by
  have := h.obj_eq s f
  subst Y
  let a := h.scalar s f
  have e : f = (λ_ X).inv ≫ a.asIso.hom ▷ X ≫ (λ_ X).hom := (h.homEquiv_scalar s rfl f).symm
  change h.scalar s (f ▷ Z) = a
  rw [e, comp_whiskerRight, comp_whiskerRight]
  exact (h.scalar_conj s (whiskerRightIso (λ_ X).symm Z) _).trans
    ((h.scalar_eq_of_comm s _ (associator_naturality_left a.asIso.hom X Z)).trans
      (h.scalar_unit_whiskerRight s a _))

/-- EGNO's formula for extracting the scalar of an endomorphism. The right inverse
object and its identification with the unit can be chosen arbitrarily. -/
theorem scalar_tensorInverse (f : X ⟶ X) (e : X ⊗ Y ≅ 𝟙_ C) :
    (h.scalar s f).asIso.hom = e.inv ≫ f ▷ Y ≫ e.hom := by
  apply h.scalar_injective s
  exact (h.scalar_aut s _).trans
    ((h.scalar_whiskerRight s f Y).symm.trans (h.scalar_conj s e.symm _).symm)

/-- The left tensor factor acts on the scalar of the right tensor factor. -/
@[simp] theorem scalar_whiskerLeft (X : C) (f : Y ⟶ Z) :
    h.scalar s (X ◁ f) = h.action X (h.scalar s f) := by
  have := h.obj_eq s f
  subst Z
  let a := h.scalar s f
  have e : f = (λ_ Y).inv ≫ a.asIso.hom ▷ Y ≫ (λ_ Y).hom := (h.homEquiv_scalar s rfl f).symm
  change h.scalar s (X ◁ f) = h.action X a
  rw [e, whiskerLeft_comp, whiskerLeft_comp]
  exact (h.scalar_conj s (whiskerLeftIso X (λ_ Y).symm) _).trans
    ((h.scalar_eq_of_comm s _ (associator_naturality_middle X a.asIso.hom Y)).symm.trans
      ((h.scalar_whiskerRight s _ _).trans (h.action_apply s X a).symm))

@[simp] theorem scalar_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) :
    h.scalar s (f ⊗ₘ g) = h.scalar s f * h.action Y (h.scalar s g) := by
  rw [tensorHom_def, scalar_comp, scalar_whiskerRight, scalar_whiskerLeft]

include s in
theorem action_one : h.action (𝟙_ C) = 1 := by
  apply MulEquiv.ext
  intro a
  exact (h.action_apply s _ a).trans
    ((h.scalar_eq_of_comm s _ (leftUnitor_naturality a.asIso.hom)).trans (h.scalar_aut s a))

include s in
theorem action_mul (X Y : C) : h.action (X ⊗ Y) = h.action X * h.action Y := by
  apply MulEquiv.ext
  intro a
  rw [MulAut.mul_apply, h.action_apply s (X ⊗ Y),
    h.scalar_eq_of_comm s _ (associator_naturality_right X Y a.asIso.hom),
    scalar_whiskerLeft, scalar_whiskerLeft, scalar_aut]

end CatLib.IsCategoricalGroup
