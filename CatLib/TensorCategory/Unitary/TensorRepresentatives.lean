/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:35:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorRepresentatives
public import CatLib.TensorCategory.Unitary.Functor
public import CatLib.TensorCategory.Unitary.Coherence

/-! # Unitary tensor representatives

A fully faithful dagger functor lifts a unitary tensor structure when
binary and nullary tensor products have unitary representatives.
The tensor lemma of Ce Shen is shared with the unitary Gray construction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CatLib.Unitary
set_option backward.isDefEq.respectTransparency false

theorem IsUnitaryIso.tensor {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
    [UnitaryMonoidalCategory C] {X Y P Q : C} {a : X ≅ Y} {b : P ≅ Q}
    (h : IsUnitaryIso a) (k : IsUnitaryIso b) : IsUnitaryIso (a ⊗ᵢ b) := by
  change dagger (a.hom ⊗ₘ b.hom) = a.inv ⊗ₘ b.inv
  rw [UnitaryMonoidalCategory.tensor_dagger,h,k]

variable {C D : Type*} [Category* C] [Category* D] [DaggerCategory C] [DaggerCategory D]
    {F : D ⥤ C} [F.Full] [F.Faithful]

theorem IsUnitaryIso.preimage (d : PreservesDagger F) {X Y : D} {e : F.obj X ≅ F.obj Y}
    (h : IsUnitaryIso e) : IsUnitaryIso (F.preimageIso e) := by
  apply F.map_injective
  change F.map (dagger (F.preimage e.hom)) = F.map (F.preimage e.inv)
  rw [d,F.map_preimage,F.map_preimage,h]

variable [MonoidalCategory C] [UnitaryMonoidalCategory C]

/-- Unitarity of constraints and compatibility with dagger descend
along a fully faithful dagger functor. -/
theorem TensorRepresentatives.unitaryMonoidal (t : TensorRepresentatives F)
    (d : PreservesDagger F) (u : IsUnitaryIso t.unitIso)
    (v : ∀ X Y, IsUnitaryIso (t.tensorIso X Y)) :
    letI := t.monoidal
    UnitaryMonoidalCategory D := by
  let := t.monoidal
  constructor
  · intro X Y X' Y' f g
    apply F.map_injective
    change F.map (dagger (F.preimage ((t.tensorIso _ _).inv ≫
      (F.map f ⊗ₘ F.map g) ≫ (t.tensorIso _ _).hom))) =
      F.map (F.preimage ((t.tensorIso _ _).inv ≫
        (F.map (dagger f) ⊗ₘ F.map (dagger g)) ≫ (t.tensorIso _ _).hom))
    rw [d,F.map_preimage,F.map_preimage,DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,
      (v _ _).dagger_inv,(v _ _).dagger_hom,UnitaryMonoidalCategory.tensor_dagger,d,d,Category.assoc]
  · intro X Y Z
    exact IsUnitaryIso.preimage d (((v _ _).symm.trans
      ((v _ _).symm.tensor (IsUnitaryIso.refl _))).trans
      ((UnitaryMonoidalCategory.associator_unitary _ _ _).trans
        (((IsUnitaryIso.refl _).tensor (v _ _)).trans (v _ _))))
  · intro X
    exact IsUnitaryIso.preimage d (((v _ _).symm.trans (u.symm.tensor
      (IsUnitaryIso.refl _))).trans (UnitaryMonoidalCategory.leftUnitor_unitary _))
  · intro X
    exact IsUnitaryIso.preimage d (((v _ _).symm.trans ((IsUnitaryIso.refl _).tensor
      u.symm)).trans (UnitaryMonoidalCategory.rightUnitor_unitary _))

/-- A dagger equivalence with unitary lifts of all objects can be made
unitary monoidal by choosing representatives for products and the unit. -/
theorem Unitary.UnitaryEssSurj.exists_monoidal (h : UnitaryEssSurj F) (d : PreservesDagger F) :
    ∃ (_ : MonoidalCategory D) (_ : F.Monoidal), UnitaryMonoidalCategory D ∧ IsUnitary F := by
  choose x e k using h
  let t : TensorRepresentatives F := {
    tensor := fun X Y => x (F.obj X ⊗ F.obj Y)
    unit := x (𝟙_ C)
    tensorIso := fun _ _ => (e _).symm
    unitIso := (e _).symm }
  let m := t.monoidal
  let strong : F.Monoidal := t.functorMonoidal
  exact ⟨m,strong,t.unitaryMonoidal d (k _).symm (fun _ _ => (k _).symm),
    d,(k _).symm,fun _ _ => (k _).symm⟩

end CatLib
