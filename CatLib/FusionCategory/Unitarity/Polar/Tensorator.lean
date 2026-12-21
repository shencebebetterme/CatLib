/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:46:56 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Polar.Whisker

/-! # The unitary part of a full dagger tensor functor -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [DaggerCategory C] [UnitaryMonoidalCategory C]
    [MonoidalCategory D] [Preadditive D] [Linear ℂ D] [CStarCategory D] [UnitaryMonoidalCategory D]

variable {F : C ⥤ D} [F.Full] (H : PreservesDagger F) (M : F.CoreMonoidal)

def unitaryPart (H : PreservesDagger F) (M : F.CoreMonoidal) : F.CoreMonoidal where
  εIso := phase M.εIso
  μIso X Y := phase (M.μIso X Y)
  μIso_hom_natural_left := by
    intro X Y f Z
    refine phase_natural (M.μIso_hom_natural_left f Z) ?_
    rw [dagger_whiskerRight,← H,← H,dagger_whiskerRight,M.μIso_hom_natural_left]
  μIso_hom_natural_right := by
    intro X Y Z f
    refine phase_natural (M.μIso_hom_natural_right Z f) ?_
    rw [dagger_whiskerLeft,← H,← H,dagger_whiskerLeft,M.μIso_hom_natural_right]
  associativity X Y Z := by
    have a : (whiskerRightIso (M.μIso X Y) (F.obj Z) ≪≫ M.μIso (X ⊗ Y) Z) ≪≫
          F.mapIso (α_ X Y Z) =
        (α_ _ _ _) ≪≫ (whiskerLeftIso (F.obj X) (M.μIso Y Z) ≪≫ M.μIso X (Y ⊗ Z)) := by
      apply Iso.ext
      simpa only [Iso.trans_hom,whiskerLeftIso_hom,whiskerRightIso_hom,Functor.mapIso_hom,
        Category.assoc] using M.associativity X Y Z
    have t := congrArg (fun f => (phase f).hom) a
    rw [phase_post _ _ (map_unitary H (associator_unitary _ _ _)),
      phase_pre _ (associator_unitary _ _ _),phase_left H M,phase_right H M,Category.assoc] at t
    exact t
  left_unitality X := by
    have a : (whiskerRightIso M.εIso (F.obj X) ≪≫ M.μIso (𝟙_ C) X) ≪≫ F.mapIso (λ_ X) =
        λ_ (F.obj X) := by
      apply Iso.ext
      simpa only [Iso.trans_hom,whiskerRightIso_hom,Functor.mapIso_hom,
        Category.assoc] using (M.left_unitality X).symm
    have t := congrArg (fun f => (phase f).hom) a
    rw [phase_post _ _ (map_unitary H (leftUnitor_unitary _)),
      phase_unit _ (leftUnitor_unitary _),phase_left H M,Category.assoc] at t
    exact t.symm
  right_unitality X := by
    have a : (whiskerLeftIso (F.obj X) M.εIso ≪≫ M.μIso X (𝟙_ C)) ≪≫ F.mapIso (ρ_ X) =
        ρ_ (F.obj X) := by
      apply Iso.ext
      simpa only [Iso.trans_hom,whiskerLeftIso_hom,Functor.mapIso_hom,
        Category.assoc] using (M.right_unitality X).symm
    have t := congrArg (fun f => (phase f).hom) a
    rw [phase_post _ _ (map_unitary H (rightUnitor_unitary _)),
      phase_unit _ (rightUnitor_unitary _),phase_right H M,Category.assoc] at t
    exact t.symm

theorem unitaryPart_unitary : letI := (unitaryPart H M).toMonoidal
                             IsUnitary F := by
  let := (unitaryPart H M).toMonoidal
  exact ⟨H,phase_unitary _,fun X Y => phase_unitary _⟩

end CatLib.Unitary
