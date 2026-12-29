/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:38:29 +08:00
-/
module

public import CatLib.TensorCategory.Center.SectionMultiplication

/-! # Naturality of the forgetful functor in the positive right action -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open MonoidalOpposite Limits MonoidallyIsomorphic DualModuleCategory PositiveAction
universe u v
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false

section
variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Forget after passing to the center of the reversed tensor category
and returning by the positive section. -/
def rightForget : Center C ⥤ C :=
  CenterOpposite.functor C ⋙ Center.forget Cᴹᵒᵖ ⋙ (mopEquiv C).inverse

instance : (rightForget C).Monoidal := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  exact (inferInstance : (CenterOpposite.functor C ⋙ Center.forget Cᴹᵒᵖ ⋙ E.inverse).Monoidal)
end

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [BraidedCategory C] [BraidedCategory D]

theorem rightForget_μ (Z W : Center C) :
    μ (rightForget C) Z W = (β_ Z.1 W.1).hom ≫ (Z.2.β W.1).inv := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  change (μ E.inverse (mop Z.1) (mop W.1) ≫ 𝟙 _) ≫
    (μ (CenterOpposite.functor C) Z W).f.unmop = _
  rw [inverse_μ,Category.comp_id,CenterOpposite.μ_unmop]

theorem natural (F : C ⥤ D) [F.Braided] [F.IsEquivalence] :
    MonoidallyIsomorphic (mapEquivalence F ⋙ rightForget D) (rightForget C ⋙ F) := by
  let i : mapEquivalence F ⋙ rightForget D ≅ rightForget C ⋙ F :=
    NatIso.ofComponents (fun Z => Iso.refl (F.obj Z.1)) (fun f =>
      (Category.comp_id (F.map f.f)).trans (Category.id_comp _).symm)
  refine ⟨i,isMonoidal_of_tensor i.hom ?_⟩
  intro Z W
  let A := (mapEquivalence F).obj Z
  have h : (A.2.β (F.obj W.1)).inv ≫ μ F Z.1 W.1 =
      μ F W.1 Z.1 ≫ F.map (Z.2.β W.1).inv := by
    rw [Iso.inv_comp_eq,mapEquivalence_crossing]
    simp only [Category.assoc,Functor.Monoidal.δ_μ_assoc,← F.map_comp,Iso.hom_inv_id,
      F.map_id,Category.comp_id]
  change (μ (rightForget D) A ((mapEquivalence F).obj W) ≫ 𝟙 _ ≫ μ F Z.1 W.1) ≫ 𝟙 _ =
    (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F Z.1 W.1 ≫ F.map (μ (rightForget C) Z W)
  rw [Category.comp_id,Category.id_comp,id_tensorHom_id,Category.id_comp,
    rightForget_μ,rightForget_μ,F.map_comp,← Category.assoc (μ F _ _),Functor.LaxBraided.braided]
  rw [Category.assoc]
  exact (congrArg ((β_ (F.obj Z.1) (F.obj W.1)).hom ≫ ·) h).trans (Category.assoc _ _ _).symm

end CatLib.SectionTransport
