/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:35:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockModule
public import CatLib.TensorCategory.Module.BlockMoritaIndecomposable

/-! # Internal Homs and indecomposability of a rectangular multifusion block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

variable [Simple U]
attribute [local instance] blockFusion action

/-- Right duality exchanges support on the left with support on the
right. This argument applies also to nonsimple objects. -/
theorem dual_column {J : A} (hj : IsIso (u.i ▷ J)) : column u (Jᘁ : A) := by
  let Y := (Jᘁ : A)
  let z := u.r ≫ u.i
  have h : unitComponent ℂ u (End.of z) = 1 := by
    apply smul_left_injective ℂ (id_nonzero U)
    simpa [z] using unitComponent_spec ℂ u z
  let cup := η_ J Y
  have le := leftUnitAction_naturality z cup
  have re := rightUnitAction_naturality z cup
  rw [leftUnitAction_tensor, leftUnitAction_of_row ℂ u hj, leftUnitAction_unit,
    h, one_smul, id_whiskerRight, Category.comp_id] at le
  rw [rightUnitAction_tensor, rightUnitAction_unit, ← le] at re
  have e : tensorLeftHomEquiv (𝟙_ A) J Y Y (ρ_ Y).hom = cup := by
    change (λ_ _).inv ≫ cup ▷ _ ≫ (α_ _ _ _).hom ≫ J ◁ (ρ_ Y).hom = cup
    rw [← rightUnitor_tensor_hom, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  have act : rightUnitAction z Y = 𝟙 Y := by
    apply (cancel_epi (ρ_ Y).hom).mp
    apply (tensorLeftHomEquiv (𝟙_ A) J Y Y).injective
    rw [Category.comp_id, tensorLeftHomEquiv_naturality, e]
    exact re
  refine ⟨⟨Y ◁ u.r, ?_, ?_⟩⟩
  · rw [← whiskerLeft_comp, u.retract, whiskerLeft_id]
  · rw [← whiskerLeft_comp]
    simpa [rightUnitAction, z, Y] using congrArg (fun f => (ρ_ Y).hom ≫ f ≫ (ρ_ Y).inv) act

variable {u v}

/-- The representing object has carrier K ⊗ J* in the ambient category. -/
def homObj (J K : M) : B :=
  ⟨K.obj ⊗ J.objᘁ, tensor_mem_block u u K.property.1 (dual_column u J.property.1)⟩

def internalHom (J K : M) : ModuleInternalHom B J K (homObj J K) where
  homEquiv {X} := {
    toFun f := (P).homMk ((tensorRightHomEquiv X.obj J.obj (J.objᘁ) K.obj).symm f.hom)
    invFun g := (block u u).homMk (tensorRightHomEquiv X.obj J.obj (J.objᘁ) K.obj g.hom)
    left_inv f := (block u u).hom_ext ((tensorRightHomEquiv X.obj J.obj (J.objᘁ) K.obj).apply_symm_apply f.hom)
    right_inv g := (P).hom_ext ((tensorRightHomEquiv X.obj J.obj (J.objᘁ) K.obj).symm_apply_apply g.hom) }
  homEquiv_comp f g := (P).hom_ext
    (tensorRightHomEquiv_symm_naturality (Y := J.obj) (Y' := J.objᘁ) (Z := K.obj) f.hom g.hom)

variable (u v) [Simple V]

/-- A nonzero object generates the rectangular block under the left action.
The epimorphism in the column already has source in the given block. -/
theorem translate_epi (J K : M) (h : ¬ IsZero J) :
    ∃ f : homObj J K ⊙ₗ J ⟶ K, Epi f := by
  let X : Column v := ⟨J.obj, J.property.2⟩
  let Y : Column v := ⟨K.obj, K.property.2⟩
  have hn : ¬ IsZero X := fun z => h (IsZero.of_full_of_faithful_of_isZero (P).ι J
    ((column v).ι.map_isZero z))
  obtain ⟨g, hg⟩ := column_translate_epi v X Y hn
  let f : homObj J K ⊙ₗ J ⟶ K := (P).homMk g.hom
  exact ⟨f, (P).ι.epi_of_epi_map (f := f) (inferInstanceAs (Epi ((column v).ι.map g)))⟩

theorem indecomposable : IsIndecomposableModuleCategory ℂ B M := by
  apply indecomposable_of_translate_hom
  intro J K hJ hK
  obtain ⟨f, hf⟩ := translate_epi u v J K hJ
  exact ⟨_, f, fun h => hK (IsZero.of_epi_eq_zero f h)⟩

end CatLib.Frobenius.LocalBlock
