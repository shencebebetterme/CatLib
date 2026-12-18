/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:31:25 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SelfBraiding

/-! # Transport of self-braiding and monodromy scalars -/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  {X Y U V : C} {b : k}

theorem self_iso (e : X ≅ U) (p : (β_ U U).hom = b • 𝟙 _) :
    (β_ X X).hom = b • 𝟙 _ := by
  apply (cancel_mono (e.hom ⊗ₘ e.hom)).mp
  rw [← braiding_naturality,p,Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp]

theorem double_iso (e : X ≅ U) (f : Y ≅ V)
    (p : (β_ U V).hom ≫ (β_ V U).hom = b • 𝟙 _) :
    (β_ X Y).hom ≫ (β_ Y X).hom = b • 𝟙 _ := by
  apply (cancel_mono (e.hom ⊗ₘ f.hom)).mp
  rw [Category.assoc,← braiding_naturality,← braiding_naturality_assoc,p,
    Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp]

theorem double_swap (p : (β_ X Y).hom ≫ (β_ Y X).hom = b • 𝟙 _) :
    (β_ Y X).hom ≫ (β_ X Y).hom = b • 𝟙 _ := by
  rw [crossing_of_double p,Linear.comp_smul,Iso.hom_inv_id]

variable (F : C ⥤ D) [F.Linear k] [F.Braided]

include F in
theorem self_map (p : (β_ X X).hom = b • 𝟙 _) :
    (β_ (F.obj X) (F.obj X)).hom = b • 𝟙 _ := by
  apply (cancel_mono (Functor.LaxMonoidal.μ F X X)).mp
  rw [← Functor.LaxBraided.braided,p,F.map_smul,F.map_id,Linear.comp_smul,
    Category.comp_id,Linear.smul_comp,Category.id_comp]

include F in
theorem double_map (p : (β_ X Y).hom ≫ (β_ Y X).hom = b • 𝟙 _) :
    (β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom = b • 𝟙 _ := by
  apply (cancel_mono (Functor.LaxMonoidal.μ F X Y)).mp
  rw [Category.assoc,← Functor.LaxBraided.braided,← Functor.LaxBraided.braided_assoc,
    ← F.map_comp,p,F.map_smul,F.map_id,Linear.comp_smul,Category.comp_id,Linear.smul_comp,
    Category.id_comp]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

theorem double_right (p : (β_ X Y).hom ≫ (β_ Y X).hom = b • 𝟙 _)
    (t : (β_ U Y).hom ≫ (β_ Y U).hom = 𝟙 _) :
    (β_ (X ⊗ U) Y).hom ≫ (β_ Y (X ⊗ U)).hom = b • 𝟙 _ := by
  have r := double_tensor X U Y b 1 (crossing_of_double p)
    (crossing_of_double (t.trans (one_smul k _).symm))
  rw [r,mul_one,Linear.smul_comp,Iso.inv_hom_id]

end CatLib.PointedBraiding
