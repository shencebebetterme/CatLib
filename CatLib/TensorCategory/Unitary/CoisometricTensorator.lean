/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:54:59 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Basic

/-! # Unitarity from coisometric tensor quotients

If a faithful dagger functor has coisometric lax tensor comparisons `q`,
then `F(f ⊗ g) = q' (Ff ⊗ Fg) q†`. Associativity descends from the
ambient unitary associator. The unit constraints descend whenever their
composites with the tensor quotients are coisometries.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
variable {C D : Type*} [Category* C] [Category* D] [DaggerCategory C] [DaggerCategory D]

/-- A coisometry satisfies `f f† = id` on its target. -/
def IsCoisometry {X Y : C} (f : X ⟶ Y) : Prop := dagger f ≫ f = 𝟙 Y

theorem IsCoisometry.id (X : C) : IsCoisometry (𝟙 X) := by simp [IsCoisometry]

theorem IsCoisometry.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCoisometry f)
    (hg : IsCoisometry g) : IsCoisometry (f ≫ g) := by
  simp only [IsCoisometry, DaggerCategory.dagger_comp, Category.assoc]
  rw [reassoc_of% hf, hg]

theorem IsCoisometry.of_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCoisometry f)
    (h : IsCoisometry (f ≫ g)) : IsCoisometry g := by
  simpa only [IsCoisometry, DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hf, Category.id_comp] using h

theorem IsCoisometry.unitary {X Y : C} {e : X ≅ Y} (h : IsCoisometry e.hom) : IsUnitaryIso e := by
  apply (cancel_mono e.hom).mp
  exact h.trans e.inv_hom_id.symm

theorem IsUnitaryIso.coisometry {X Y : C} {e : X ≅ Y} (h : IsUnitaryIso e) : IsCoisometry e.hom := by
  change dagger e.hom ≫ e.hom = _
  rw [h, e.inv_hom_id]

variable [MonoidalCategory C] [MonoidalCategory D] [UnitaryMonoidalCategory D]

theorem IsCoisometry.tensor {X Y Z W : D} {f : X ⟶ Y} {g : Z ⟶ W}
    (hf : IsCoisometry f) (hg : IsCoisometry g) : IsCoisometry (f ⊗ₘ g) := by
  unfold IsCoisometry at *
  rw [UnitaryMonoidalCategory.tensor_dagger, tensorHom_comp_tensorHom, hf, hg, id_tensorHom_id]

variable (F : C ⥤ D) [F.Faithful] [F.LaxMonoidal]
  (adj : ∀ {X Y : C} (f : X ⟶ Y), F.map (dagger f) = dagger (F.map f))
  (q : ∀ X Y : C, IsCoisometry (μ F X Y))
include adj q

/-- The associator and tensor of arrows descend through coisometric quotients.
For the two unitors the required coisometries are the actions on `𝟙 ⊗ X` and `X ⊗ 𝟙`. -/
theorem UnitaryMonoidalCategory.ofCoisometricTensorator
    (l : ∀ X : C, IsCoisometry (μ F (𝟙_ C) X ≫ F.map (λ_ X).hom))
    (r : ∀ X : C, IsCoisometry (μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom)) : UnitaryMonoidalCategory C := by
  have lift {X Y : C} (e : X ≅ Y) (h : IsCoisometry (F.map e.hom)) : IsUnitaryIso e := by
    apply F.map_injective
    rw [adj]
    exact IsCoisometry.unitary (e := F.mapIso e) h
  have tensor {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
      F.map (f ⊗ₘ g) = dagger (μ F X Z) ≫ (F.map f ⊗ₘ F.map g) ≫ μ F Y W := by
    rw [μ_natural, reassoc_of% (q X Z)]
  constructor
  · intro X Y Z W f g
    apply F.map_injective
    rw [adj, tensor, tensor, adj, adj]
    simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger, UnitaryMonoidalCategory.tensor_dagger,
      Category.assoc]
  · intro X Y Z
    apply lift
    have a := (q X Y).tensor (IsCoisometry.id (F.obj Z))
    rw [tensorHom_id] at a
    have b := (IsCoisometry.id (F.obj X)).tensor (q Y Z)
    rw [id_tensorHom] at b
    apply (a.comp (q (X ⊗ Y) Z)).of_comp
    rw [Category.assoc, associativity]
    exact (UnitaryMonoidalCategory.associator_unitary _ _ _).coisometry.comp (b.comp (q X (Y ⊗ Z)))
  · exact fun X => lift _ ((q _ _).of_comp (l X))
  · exact fun X => lift _ ((q _ _).of_comp (r X))

end CatLib
