/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:38:54 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.BinaryMetric
public import CatLib.FusionCategory.ObjectPresentation
public import CatLib.FusionCategory.Unitarity.StrictModular
public import CatLib.TensorCategory.Unitary.Conjugate
public import CatLib.CategoryTheory.Linear.BraidedGenerators
public import CatLib.TensorCategory.Ribbon.Pullback

/-! # Adjoints on presented objects and binary products

A presentation of an object carries a change of coordinates. A tensor
product carries the tensor of the two changes followed by the joint
metric correction. The braiding is unitary by invariance of the corrected
metric. The construction by itself imposes no isometry condition on the
associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory MonoidalCategory BraidedCategory TensorCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [CStarCategory C]

private theorem conjugated_adj {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} (a : X ≅ X) (b : Y ≅ Y)
    (h : g ≫ (a.hom ≫ dagger a.hom) = (b.hom ≫ dagger b.hom) ≫ dagger f) :
    dagger (a.inv ≫ f ≫ b.hom) = b.inv ≫ g ≫ a.hom := by
  rw [DaggerCategory.dagger_comp,DaggerCategory.dagger_comp]
  apply (cancel_epi b.hom).mp
  apply (cancel_mono (DaggerCategory.daggerIso a).hom).mp
  change (_ ≫ _) ≫ dagger a.hom = (_ ≫ _) ≫ dagger a.hom
  simpa only [Category.assoc,Iso.hom_inv_id_assoc,← DaggerCategory.dagger_comp,
    Iso.inv_hom_id, DaggerCategory.dagger_id,Category.comp_id] using h.symm

variable (w : ∀ X Y : C, X ⊗ Y ≅ X ⊗ Y)

/-- Presentation by a choice of coordinates on every object. -/
def binaryPresentation : ObjectPresentation ℂ C where
  Label X := X ≅ X
  choose X := Iso.refl X
  unit := Iso.refl _
  tensor {X Y} a b := (a ⊗ᵢ b) ≪≫ w X Y
  right _ := Iso.refl _
  left _ := Iso.refl _

namespace Binary
local notation "P" => binaryPresentation w
local notation "E" => ObjectPresentation.eval (binaryPresentation w)

abbrev coord (X : (P).Obj) : (E).obj X ≅ (E).obj X := (P).label X

abbrev realization := conjFunctor (E) (coord w)

instance : (realization w).IsEquivalence := Functor.isEquivalence_of_iso (conjFunctorIso (E) (coord w))
instance : (realization w).Additive := Functor.additive_of_iso (conjFunctorIso (E) (coord w))
instance : (realization w).Linear ℂ := Functor.linear_of_iso ℂ (conjFunctorIso (E) (coord w))

instance cstar : CStarCategory (P).Obj :=
  CStarCategory.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful (realization w))

theorem adjoint : Unitary.PreservesDagger (realization w) :=
  fun _ => (Functor.FullyFaithful.ofFullyFaithful (realization w)).map_preimage _

omit [CStarCategory C] in
theorem map_tensor {X Y U V : (P).Obj} (f : X ⟶ Y) (g : U ⟶ V) :
    (realization w).map (f ⊗ₘ g) = (w ((E).obj X) ((E).obj U)).inv ≫
      ((realization w).map f ⊗ₘ (realization w).map g) ≫ (w ((E).obj Y) ((E).obj V)).hom := by
  change ((w _ _).inv ≫ ((coord w X).inv ⊗ₘ (coord w U).inv)) ≫
    ((E).map f ⊗ₘ (E).map g) ≫ ((coord w Y).hom ⊗ₘ (coord w V).hom) ≫ _ = _
  simp only [realization,conjFunctor_map,Category.assoc,← tensorHom_comp_tensorHom]

theorem tensor_dagger
    (h : TensorMetric (fun X Y => (w X Y).hom ≫ dagger (w X Y).hom))
    {X Y U V : (P).Obj} (f : X ⟶ Y) (g : U ⟶ V) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g := by
  apply (realization w).map_injective
  rw [adjoint,map_tensor,map_tensor,adjoint,adjoint]
  apply conjugated_adj
  have e :=
    h (dagger ((realization w).map f)) (dagger ((realization w).map g))
  simp only [DaggerCategory.dagger_dagger] at e
  exact e

variable [BraidedCategory C]

instance braiding : BraidedCategory (P).Obj := BraidedCategory.ofFullyFaithful (E)
instance braided : (E).Braided := TensorGenerators.pullBraided (E)

omit [CStarCategory C] in
theorem map_crossing (X Y : (P).Obj) :
    (realization w).map (β_ X Y).hom = (w ((E).obj X) ((E).obj Y)).inv ≫
      (β_ ((E).obj X) ((E).obj Y)).hom ≫ (w ((E).obj Y) ((E).obj X)).hom := by
  have e : (E).map (β_ X Y).hom = (β_ ((E).obj X) ((E).obj Y)).hom := by
    rw [Functor.map_braiding]
    change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id]
  change ((w _ _).inv ≫ ((coord w X).inv ⊗ₘ (coord w Y).inv)) ≫
    (E).map (β_ X Y).hom ≫ ((coord w Y).hom ⊗ₘ (coord w X).hom) ≫ _ = _
  rw [e,Category.assoc,braiding_naturality_assoc,tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id,Iso.inv_hom_id,tensorHom_id,id_whiskerRight,Category.id_comp]

theorem crossing_unitary
    (h : ∀ X Y, (β_ X Y).hom ≫ ((w Y X).hom ≫ dagger (w Y X).hom) ≫ dagger (β_ X Y).hom =
        (w X Y).hom ≫ dagger (w X Y).hom) (X Y : (P).Obj) :
    IsUnitaryIso (β_ X Y) := by
  apply (cancel_epi (β_ X Y).hom).mp
  rw [Iso.hom_inv_id]
  apply (realization w).map_injective
  rw [Functor.map_comp,adjoint,map_crossing,(realization w).map_id]
  let x := (E).obj X
  let y := (E).obj Y
  have a : (β_ x y).inv ≫ ((w x y).hom ≫ dagger (w x y).hom) =
      ((w y x).hom ≫ dagger (w y x).hom) ≫ dagger (β_ x y).hom := by
    rw [← h x y,Iso.inv_hom_id_assoc]
  change ((w x y).inv ≫ (β_ x y).hom ≫ (w y x).hom) ≫ dagger ((w x y).inv ≫ (β_ x y).hom ≫ (w y x).hom) = 𝟙 (x ⊗ y)
  rw [conjugated_adj _ _ a]
  simp

omit [BraidedCategory C] in
theorem left_unitary (h : ∀ X, IsUnitaryIso ((λ_ X).symm ≪≫ w (𝟙_ C) X))
    (X : (P).Obj) : IsUnitaryIso (λ_ X) := by
  have m : (realization w).map (λ_ X).inv =
      (λ_ ((E).obj X)).inv ≫ (w (𝟙_ C) ((E).obj X)).hom := by
    change (coord w X).inv ≫ (λ_ ((E).obj X)).inv ≫ (𝟙 _ ⊗ₘ (coord w X).hom) ≫ _ = _
    rw [leftUnitor_inv_naturality_assoc,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
      Category.id_comp,Iso.inv_hom_id,tensorHom_id,id_whiskerRight,Category.id_comp]
    rfl
  apply IsUnitaryIso.symm (e := (λ_ X).symm)
  apply (cancel_epi (λ_ X).inv).mp
  change (λ_ X).inv ≫ dagger (λ_ X).inv = (λ_ X).inv ≫ (λ_ X).hom
  rw [Iso.inv_hom_id]
  apply (realization w).map_injective
  rw [Functor.map_comp,adjoint,m,(realization w).map_id]
  let z := (E).obj X
  let e := (λ_ z).symm ≪≫ w (𝟙_ C) z
  change e.hom ≫ dagger e.hom = 𝟙 z
  rw [show dagger e.hom = e.inv from h z,Iso.hom_inv_id]

theorem right_unitary (b : ∀ X Y : (P).Obj, IsUnitaryIso (β_ X Y))
    (l : ∀ X : (P).Obj, IsUnitaryIso (λ_ X)) (X : (P).Obj) : IsUnitaryIso (ρ_ X) := by
  rw [show ρ_ X = β_ X (𝟙_ _) ≪≫ λ_ X from (Iso.ext (braiding_leftUnitor X)).symm]
  exact (b _ _).trans (l _)

end Binary
end CatLib.CStarCategory
