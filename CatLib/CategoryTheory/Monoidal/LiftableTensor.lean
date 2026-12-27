/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:46:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorRepresentatives
public import Mathlib.CategoryTheory.Groupoid

/-! # Lifting tensor representatives through a faithful groupoid functor

When the functor is only faithful, lifting the tensor of arrows, the associator,
and the two unit constraints suffices. All coherence equations descend from
the target, and whiskering is the tensor of an arrow with an identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorRepresentatives
open CategoryTheory MonoidalCategory
variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] {F : D ⥤ C}

/-- The four existence conditions for a system of tensor representatives. -/
structure Liftable (t : TensorRepresentatives F) : Prop where
  tensor : ∀ {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y'),
    ∃ a : t.tensor X Y ⟶ t.tensor X' Y', (t.tensorIso X Y).hom ≫ F.map a =
      (F.map f ⊗ₘ F.map g) ≫ (t.tensorIso X' Y').hom
  assoc : ∀ X Y Z, ∃ a : t.tensor (t.tensor X Y) Z ⟶ t.tensor X (t.tensor Y Z),
    (t.tensorIso X Y).hom ▷ F.obj Z ≫ (t.tensorIso (t.tensor X Y) Z).hom ≫ F.map a =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (t.tensorIso Y Z).hom ≫
        (t.tensorIso X (t.tensor Y Z)).hom
  left : ∀ X, ∃ a : t.tensor t.unit X ⟶ X,
    (t.tensorIso t.unit X).hom ≫ F.map a = t.unitIso.inv ▷ F.obj X ≫ (λ_ (F.obj X)).hom
  right : ∀ X, ∃ a : t.tensor X t.unit ⟶ X,
    (t.tensorIso X t.unit).hom ≫ F.map a = F.obj X ◁ t.unitIso.inv ≫ (ρ_ (F.obj X)).hom

namespace Liftable

variable {t : TensorRepresentatives F} (h : t.Liftable) [IsGroupoid D]

/-- The operations obtained by choosing lifts. -/
@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct D where
  tensorObj := t.tensor
  tensorUnit := t.unit
  tensorHom f g := (h.tensor f g).choose
  whiskerLeft X _ _ g := (h.tensor (𝟙 X) g).choose
  whiskerRight f Y := (h.tensor f (𝟙 Y)).choose
  associator X Y Z := asIso (h.assoc X Y Z).choose
  leftUnitor X := asIso (h.left X).choose
  rightUnitor X := asIso (h.right X).choose

/-- Every chosen operation has the required image. -/
def inducing : letI := h.monoidalStruct; Monoidal.InducingFunctorData F := by
  letI := h.monoidalStruct
  refine {
    μIso := t.tensorIso
    εIso := t.unitIso
    tensorHom_eq := fun {_ _ _ _} f g => (Iso.eq_inv_comp _).mpr (h.tensor f g).choose_spec
    whiskerLeft_eq := ?_
    whiskerRight_eq := ?_
    associator_eq := ?_
    leftUnitor_eq := ?_
    rightUnitor_eq := ?_ }
  · intro X Y Y' g
    apply (Iso.eq_inv_comp _).mpr
    refine (h.tensor (𝟙 X) g).choose_spec.trans ?_
    rw [Functor.map_id, id_tensorHom]
  · intro X X' f Y
    apply (Iso.eq_inv_comp _).mpr
    refine (h.tensor f (𝟙 Y)).choose_spec.trans ?_
    rw [Functor.map_id, tensorHom_id]
  · intro X Y Z
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
      id_tensorHom, Category.assoc]
    apply (Iso.eq_inv_comp _).mpr
    apply (cancel_epi ((t.tensorIso X Y).hom ▷ F.obj Z)).mp
    rw [hom_inv_whiskerRight_assoc]
    exact (h.assoc X Y Z).choose_spec
  · intro X
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
      Category.assoc]
    exact (Iso.eq_inv_comp _).mpr (h.left X).choose_spec
  · intro X
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
      Category.assoc]
    exact (Iso.eq_inv_comp _).mpr (h.right X).choose_spec

variable [F.Faithful]

/-- Lifting through a faithful functor gives a monoidal groupoid. -/
@[instance_reducible] def monoidal : MonoidalCategory D :=
  letI := h.monoidalStruct
  Monoidal.induced F h.inducing

/-- The original functor is strong monoidal for this structure. -/
@[instance_reducible] def functorMonoidal : letI := h.monoidal; F.Monoidal :=
  letI := h.monoidalStruct
  Monoidal.fromInducedMonoidal F h.inducing

end Liftable
end CatLib.TensorRepresentatives
