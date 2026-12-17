/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:33:04 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FiberGauge

/-! # Normalization of the relative twist (EGNO 5.12.2 and 5.12.6)

If two normalized comparisons have the same unit identification, their
twist is the identity in each unit slot.
-/

@[expose] public section
namespace CatLib.QuasiFiberStructure
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] {F : C ⥤ ModuleCat.{w} k}
    {J K : QuasiFiberStructure k F}

theorem twist_app_unit_left (hJ : J.IsNormalized) (hK : K.IsNormalized)
    (hu : J.unitIso = K.unitIso) (X : C) :
    (J.twist K).hom.app (𝟙_ C, X) = 𝟙 (F.obj (𝟙_ C) ⊗ F.obj X) := by
  suffices h : K.tensorIso.hom.app (𝟙_ C, X) = J.tensorIso.hom.app (𝟙_ C, X) by
    change K.tensorIso.hom.app (𝟙_ C, X) ≫ J.tensorIso.inv.app (𝟙_ C, X) = _
    rw [h]
    exact J.tensorIso.hom_inv_id_app _
  apply (cancel_epi (J.unitIso.hom ▷ F.obj X)).mp
  apply (cancel_mono (F.map (λ_ X).hom)).mp
  rw [Category.assoc, Category.assoc, hJ.1 X, hu, hK.1 X]

theorem twist_app_unit_right (hJ : J.IsNormalized) (hK : K.IsNormalized)
    (hu : J.unitIso = K.unitIso) (X : C) :
    (J.twist K).hom.app (X, 𝟙_ C) = 𝟙 (F.obj X ⊗ F.obj (𝟙_ C)) := by
  suffices h : K.tensorIso.hom.app (X, 𝟙_ C) = J.tensorIso.hom.app (X, 𝟙_ C) by
    change K.tensorIso.hom.app (X, 𝟙_ C) ≫ J.tensorIso.inv.app (X, 𝟙_ C) = _
    rw [h]
    exact J.tensorIso.hom_inv_id_app _
  apply (cancel_epi (F.obj X ◁ J.unitIso.hom)).mp
  apply (cancel_mono (F.map (ρ_ X).hom)).mp
  rw [Category.assoc, Category.assoc, hJ.2 X, hu, hK.2 X]

end CatLib.QuasiFiberStructure
