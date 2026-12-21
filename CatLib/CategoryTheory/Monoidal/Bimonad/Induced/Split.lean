/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:05:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Tensor
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Oplax
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The comonoidal comparison with tensoring by the induced coalgebra -/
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
variable [∀ X, IsIso (u a X)]

omit [U.Monoidal] [a.IsMonoidal] in
theorem crossed (X : D) :
    u a X ≫ d ▷ X ≫ (α_ H H X).hom ≫ H ◁ s a X ≫ (α_ H X H).inv =
      r F (U.obj X) ≫ u a X ▷ H := by
  rw [← lu_assoc,← whiskerLeft_comp_assoc,slide,lv_assoc,Iso.hom_inv_id,comp_id]

theorem split (X Y : D) :
    u a (X ⊗ Y) ≫ d ▷ (X ⊗ Y) ≫ CentralHopf.cross H (s a X) Y =
      δ (U ⋙ F) X Y ≫ (u a X ⊗ₘ u a Y) := by
  rw [u_tensor_assoc,← balance a X Y (u a X),← crossed]
  congr 1
  simp only [CentralHopf.cross,MonoidalCategory.tensorHom_def']
  monoidal

theorem comparison_tensor (X Y : D) :
    letI := coalgebra F
    letI := (central a).oplax
    u a (X ⊗ Y) ≫ δ (tensorLeft H) X Y =
      δ (U ⋙ F) X Y ≫ (u a X ⊗ₘ u a Y) := split a X Y

theorem comparison_unit :
    letI := coalgebra F
    letI := (central a).oplax
    u a (𝟙_ D) ≫ η (tensorLeft H) = η (U ⋙ F) := by
  change u a (𝟙_ D) ≫ η F ▷ _ ≫ (λ_ _).hom = F.map (η U) ≫ η F
  rw [u_counit_assoc,Iso.inv_hom_id,comp_id]
  exact counit_unit a

end CatLib.Bimonad.Induced
