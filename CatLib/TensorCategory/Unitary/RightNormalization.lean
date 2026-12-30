/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:19:21 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Iso
public import CatLib.CategoryTheory.Dagger.UnitaryMap
public import CatLib.TensorCategory.Module.BimoduleFunctors
public import CatLib.TensorCategory.Module.RestrictedBimodule
public import CatLib.TensorCategory.Unitary.BimoduleSections
public import CatLib.TensorCategory.Unitary.Coherence

/-! # Normalizing a comparison from a right regular module

Take the unitary part at the tensor unit. Full faithfulness gives a
correction on the tensor factor. Commuting with all right translations
propagates the unitary comparison to every object.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LeftLinear Functor.LaxLeftLinear CStarCategory UnitaryMonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction DaggerCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 4096

variable {D N : Type*} [Category* D] [Category* N] [MonoidalCategory D]
    [DaggerCategory D] [UnitaryMonoidalCategory D]

section
variable [Preadditive N] [Linear ℂ N] [CStarCategory N]
    {H : D ⥤ N} [H.Full] [H.Faithful] {X : D} {A : N}

/-- The automorphism of the first tensor factor which replaces an isomorphism
at the unit by its polar phase, up to the right unitor. -/
def phaseAdjustment (e : A ≅ H.obj (X ⊗ 𝟙_ D)) : X ≅ X :=
  let t := e ≪≫ H.mapIso (ρ_ X)
  H.preimageIso (t.symm ≪≫ phase t)

theorem phaseAdjustment_unitary (h : PreservesDagger H) (e : A ≅ H.obj (X ⊗ 𝟙_ D)) :
    IsUnitaryIso (e ≪≫ H.mapIso (whiskerRightIso (phaseAdjustment e) (𝟙_ D))) := by
  let t := e ≪≫ H.mapIso (ρ_ X)
  have eq : e ≪≫ H.mapIso (whiskerRightIso (phaseAdjustment e) (𝟙_ D)) =
      phase t ≪≫ (H.mapIso (ρ_ X)).symm := by
    apply Iso.ext
    apply (cancel_mono (H.map (ρ_ X).hom)).mp
    change (e.hom ≫ H.map ((phaseAdjustment e).hom ▷ 𝟙_ D)) ≫ H.map (ρ_ X).hom =
      ((phase t).hom ≫ H.map (ρ_ X).inv) ≫ H.map (ρ_ X).hom
    rw [assoc,← H.map_comp,rightUnitor_naturality,H.map_comp,← assoc,assoc (phase t).hom,
      ← H.map_comp,Iso.inv_hom_id,H.map_id,comp_id]
    change t.hom ≫ H.map (H.preimage (t.inv ≫ (phase t).hom)) = _
    rw [H.map_preimage,Iso.hom_inv_id_assoc]
  rw [eq]
  exact (phase_unitary t).trans (map_unitary h (rightUnitor_unitary _)).symm

end

section
variable [MonoidalRightAction D N] {H : D ⥤ N} [H.LeftLinear Dᴹᵒᵖ] {X : D}
    {L : N ⥤ N} (e : ∀ m : D, L.obj (H.obj m) ≅ H.obj (X ⊗ m))
    {c : ∀ (n : N) (Y : D), L.obj (n ⊙ᵣ Y) ≅ L.obj n ⊙ᵣ Y}

omit [DaggerCategory D] [UnitaryMonoidalCategory D] in
/-- Postcomposition by the same change of basis on the left tensor factor
commutes with every right translation. -/
theorem corrected_interchange
    (comm : ∀ m Y : D, (c (H.obj m) Y).hom ≫ (e m).hom ⊵ᵣ Y ≫ μₗ H (mop Y) (X ⊗ m) =
      L.map (μₗ H (mop Y) m) ≫ (e (m ⊗ Y)).hom ≫ H.map (α_ X m Y).inv)
    (w : X ≅ X) (m Y : D) :
    (c (H.obj m) Y).hom ≫ ((e m).hom ≫ H.map (w.hom ▷ m)) ⊵ᵣ Y ≫ μₗ H (mop Y) (X ⊗ m) =
      L.map (μₗ H (mop Y) m) ≫ ((e (m ⊗ Y)).hom ≫ H.map (w.hom ▷ (m ⊗ Y))) ≫
        H.map (α_ X m Y).inv := by
  have r : (H.map (w.hom ▷ m) ⊵ᵣ Y) ≫ μₗ H (mop Y) (X ⊗ m) =
      μₗ H (mop Y) (X ⊗ m) ≫ H.map (w.hom ▷ m ▷ Y) :=
    μₗ_naturality_right H (mop Y) (w.hom ▷ m)
  rw [MonoidalRightAction.comp_actionHomLeft,assoc,r,assoc (e (m ⊗ Y)).hom,← H.map_comp,
    associator_inv_naturality_left,H.map_comp]
  exact (reassoc_of% comm m Y) _

variable [DaggerCategory N] [DaggerAction Dᴹᵒᵖ N]

/-- Testing a comparison on the tensor unit suffices. Neither the acting
category nor the target is assumed semisimple here. -/
theorem unitary_correction_of_unit
    (nat : ∀ {m n : D} (f : m ⟶ n), L.map (H.map f) ≫ (e n).hom =
      (e m).hom ≫ H.map (X ◁ f))
    (comm : ∀ m Y : D, (c (H.obj m) Y).hom ≫ (e m).hom ⊵ᵣ Y ≫ μₗ H (mop Y) (X ⊗ m) =
      L.map (μₗ H (mop Y) m) ≫ (e (m ⊗ Y)).hom ≫ H.map (α_ X m Y).inv)
    (dH : PreservesDagger H) (dL : PreservesDagger L)
    (uc : ∀ n Y, IsUnitaryIso (c n Y))
    (ur : ∀ (Y : Dᴹᵒᵖ) (m : D), IsUnitaryIso (μₗIso H Y m))
    (w : X ≅ X)
    (hw : IsUnitaryIso (e (𝟙_ D) ≪≫ H.mapIso (whiskerRightIso w (𝟙_ D)))) (Y : D) :
    IsUnitaryIso (e Y ≪≫ H.mapIso (whiskerRightIso w Y)) := by
  let a (m : D) := e m ≪≫ H.mapIso (whiskerRightIso w m)
  have dR : PreservesDagger (MonoidalRightAction.actionRight N Y) :=
    fun f => (DaggerAction.acted (mop Y) f).symm
  have t : IsUnitaryIso (a (𝟙_ D ⊗ Y)) := by
    refine IsUnitaryIso.of_square (map_unitary dL (ur (mop Y) (𝟙_ D)))
      (map_unitary dH (associator_unitary X (𝟙_ D) Y).symm)
      ((uc _ Y).trans ((map_unitary dR hw).trans (ur (mop Y) (X ⊗ 𝟙_ D)))) ?_
    exact (corrected_interchange e comm w (𝟙_ D) Y).symm
  have u : IsUnitaryIso (whiskerLeftIso X (λ_ Y)) := by
    change dagger (X ◁ (λ_ Y).hom) = X ◁ (λ_ Y).inv
    rw [dagger_whiskerLeft,dagger_leftUnitor]
  refine IsUnitaryIso.of_square (map_unitary dL (map_unitary dH (leftUnitor_unitary Y)))
    (IsUnitaryIso.refl _) (t.trans (map_unitary dH u)) ?_
  rw [Iso.refl_hom, comp_id]
  change L.map (H.map (λ_ Y).hom) ≫ (e Y).hom ≫ H.map (w.hom ▷ Y) =
    ((e (𝟙_ D ⊗ Y)).hom ≫ H.map (w.hom ▷ (𝟙_ D ⊗ Y))) ≫ H.map (X ◁ (λ_ Y).hom)
  rw [← assoc,nat,assoc,assoc,← H.map_comp,← H.map_comp,whisker_exchange]

end

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
    [Preadditive N] [Linear ℂ N] [CStarCategory N]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
    [DaggerAction C N] [DaggerAction Dᴹᵒᵖ N]

/-- Each left lineator of a right-unitary bimodule embedding of the regular
target can be normalized by an automorphism of the acting object. -/
theorem exists_left_correction (F : C ⥤ D) [F.Monoidal] (u : UnitaryInterchange C D N) :
    letI := RestrictAction.action F D
    letI := RestrictAction.bimodule F D D
    ∀ (H : BimoduleFunctor C D D N) [H.toFunctor.Full] [H.toFunctor.Faithful],
      PreservesDagger H.toFunctor →
      (∀ (Y : Dᴹᵒᵖ) (m : D), IsUnitaryIso (μₗIso H.toFunctor Y m)) →
      ∃ w : ∀ X : C, F.obj X ≅ F.obj X, ∀ (X : C) (m : D),
        IsUnitaryIso (μₗIso H.toFunctor X m ≪≫ H.toFunctor.mapIso (whiskerRightIso (w X) m)) := by
  let := RestrictAction.action F D
  let := RestrictAction.bimodule F D D
  intro H _ _ d r
  let w (X : C) := phaseAdjustment (H := H.toFunctor) (X := F.obj X)
    (μₗIso H.toFunctor X (𝟙_ D))
  refine ⟨w, fun X m => ?_⟩
  let L := actionLeft N X
  have dL : PreservesDagger L := fun f => (DaggerAction.acted X f).symm
  exact unitary_correction_of_unit (X := F.obj X) (H := H.toFunctor) (L := L)
    (c := fun n Y => μₗIso (MonoidalRightAction.actionRight N Y) X n)
    (fun n => μₗIso H.toFunctor X n)
    (fun f => μₗ_naturality_right H.toFunctor X f)
    (fun n Y => H.interchange X n Y) d dL (u X) r (w X)
    (phaseAdjustment_unitary (X := F.obj X) d (μₗIso H.toFunctor X (𝟙_ D))) m

end CatLib.Unitary.Modules
