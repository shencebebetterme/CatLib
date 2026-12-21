/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:04:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Crossing

/-! # Projecting the comonoidal comparison of the comonad -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)
local notation "G" => U ⋙ F
local notation "d" => l F (𝟙_ C)
local notation "e" => counit a
variable [U.Monoidal] [a.IsMonoidal]

theorem e_tensor (X Y : D) : e (X ⊗ Y) = F.map (δ U X Y) ≫ δ F (U.obj X) (U.obj Y) ≫
    (e X ⊗ₘ e Y) := counit_tensor a X Y

@[reassoc] theorem u_tensor (X Y : D) :
    u a (X ⊗ Y) = δ (U ⋙ F) X Y ≫ (u a X ⊗ₘ e Y) ≫ (α_ H X Y).hom := by
  rw [u,e_tensor,whiskerLeft_comp,← l_nat_assoc,whiskerLeft_comp,l_tensor_assoc,
    Functor.OplaxMonoidal.comp_δ,assoc,← id_tensorHom,← associator_naturality,
    id_tensorHom,← assoc (l F (U.obj X) ▷ _),whiskerRight_comp_tensorHom]
  rfl

@[reassoc] theorem v_tensor (X Y : D) :
    v a (X ⊗ Y) = δ (U ⋙ F) X Y ≫ (e X ⊗ₘ v a Y) ≫ (α_ X Y H).inv := by
  rw [v,e_tensor,comp_whiskerRight,← r_nat_assoc,comp_whiskerRight,r_tensor_assoc,
    Functor.OplaxMonoidal.comp_δ,assoc,← tensorHom_id,← associator_inv_naturality,
    tensorHom_id,← assoc (F.obj (U.obj X) ◁ _),whiskerLeft_comp_tensorHom]
  rfl

omit [a.IsMonoidal] in
@[reassoc] theorem balance {W : D} (X Y : D) (p : F.obj (U.obj X) ⟶ W) :
    δ (U ⋙ F) X Y ≫ ((r F (U.obj X) ≫ p ▷ H) ⊗ₘ e Y) ≫ (α_ W H Y).hom =
      δ (U ⋙ F) X Y ≫ (p ⊗ₘ u a Y) := by
  rw [u,← whiskerRight_comp_tensorHom,← whiskerLeft_comp_tensorHom,
    assoc,← tensorHom_id p,associator_naturality,id_tensorHom,comp_δ,assoc,assoc]
  simp only [Functor.comp_obj,middle_assoc]

omit [a.IsMonoidal] in
@[reassoc] theorem balanced (X Y : D) :
    δ (U ⋙ F) X Y ≫ (v a X ⊗ₘ e Y) ≫ (α_ X H Y).hom =
      δ (U ⋙ F) X Y ≫ (e X ⊗ₘ u a Y) := by
  exact balance a X Y (e X)

variable [∀ X, IsIso (u a X)]

theorem s_tensor (X Y : D) :
    s a (X ⊗ Y) = (α_ H X Y).inv ≫ s a X ▷ Y ≫ (α_ X H Y).hom ≫
      X ◁ s a Y ≫ (α_ X Y H).inv := by
  rw [← cancel_epi (u a (X ⊗ Y)),slide,v_tensor,u_tensor_assoc,Iso.hom_inv_id_assoc,
    ← assoc (u a X ⊗ₘ _),tensorHom_comp_whiskerRight,slide,balanced_assoc,
    ← assoc (e X ⊗ₘ _),tensorHom_comp_whiskerLeft,slide]

/-- The induced lax central coalgebra of a left pre-Hopf adjunction. -/
def central : letI := coalgebra F; LaxCentralCoalgebra H := by
  let := coalgebra F
  exact {
    s := s a
    natural := s_nat a
    unit := s_one a
    tensor := s_tensor a
    counit := s_counit a
    comul := s_comul a }

end CatLib.Bimonad.Induced
