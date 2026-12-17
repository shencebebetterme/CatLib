/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:51:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenter
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Comparing relative half-braidings

When right tensoring by the central object is fully faithful, the
difference of two relative half-braidings is a monoidal automorphism
of the identity on the subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeHalfBraiding
open CategoryTheory MonoidalCategory Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : D ⥤ C} [F.Monoidal] [F.Full] [F.Faithful] {X : C}
    [(tensorRight X).Full] [(tensorRight X).Faithful] (b d : RelativeHalfBraiding F X)

def differenceApp (V : D) : V ≅ V :=
  (F ⋙ tensorRight X).preimageIso ((b.β V).symm ≪≫ d.β V)

@[reassoc] theorem differenceApp_spec (V : D) :
    (b.β V).hom ≫ F.map (b.differenceApp d V).hom ▷ X = (d.β V).hom := by
  have h : F.map (b.differenceApp d V).hom ▷ X = (b.β V).inv ≫ (d.β V).hom :=
    (F ⋙ tensorRight X).map_preimage _
  rw [h,Iso.hom_inv_id_assoc]

def difference : 𝟭 D ≅ 𝟭 D :=
  NatIso.ofComponents (b.differenceApp d) fun {V W} f => by
    apply F.map_injective
    apply (tensorRight X).map_injective
    apply (cancel_epi (b.β V).hom).mp
    change (b.β V).hom ≫ F.map (f ≫ _) ▷ X = (b.β V).hom ≫ F.map (_ ≫ f) ▷ X
    rw [F.map_comp, F.map_comp, comp_whiskerRight, comp_whiskerRight, ← Category.assoc,
      ← b.naturality, Category.assoc, differenceApp_spec, differenceApp_spec_assoc, d.naturality]

@[reassoc] theorem difference_spec (V : D) :
    (b.β V).hom ≫ F.map ((b.difference d).hom.app V) ▷ X = (d.β V).hom :=
  b.differenceApp_spec d V

instance : (b.difference d).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro V W
  let a := (b.difference d).hom
  change 𝟙 _ ≫ a.app (V ⊗ W) = (a.app V ⊗ₘ a.app W) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  apply F.map_injective
  apply (tensorRight X).map_injective
  apply (cancel_epi (X ◁ (μIso F V W).hom ≫ (b.β (V ⊗ W)).hom)).mp
  change _ ≫ F.map (a.app (V ⊗ W)) ▷ X = _ ≫ F.map (a.app V ⊗ₘ a.app W) ▷ X
  rw [Category.assoc, difference_spec, d.monoidal, b.monoidal]
  simp only [Category.assoc, μIso_hom]
  rw [← comp_whiskerRight, ← Functor.LaxMonoidal.μ_natural, comp_whiskerRight,
    tensorHom_def', comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_middle_assoc, ← associator_inv_naturality_left_assoc,
    ← whiskerLeft_comp_assoc, difference_spec, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, difference_spec]
  rfl

end CatLib.RelativeHalfBraiding
