/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:00:05 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DominantComposite
public import CatLib.CategoryTheory.Monad.LinearExtension
public import CatLib.CategoryTheory.Monoidal.Centralizer.Image
public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Condensation.AugmentedBraiding

/-! # Descent along a transparent algebra

A character of the image of a transparent connected étale algebra factors
a dominant braided tensor functor through its module category. The factor
is an equivalence when the global dimension drops by the dimension of
the algebra. The proof also identifies restriction to free modules.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section Image
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] [RigidCategory D]
    (F : C ⥤ D) [F.Braided] {A : C} (tr : ∀ X : C, Centralizes X A)

include tr in
/-- The image of a transparent object stays transparent under a dominant
braided tensor functor. -/
theorem IsDominant.transparent_image (dom : IsDominant F) (Y : D) :
    Centralizes Y (F.obj A) := by
  obtain ⟨X,T,j,p,hj,hp⟩ := dom Y
  have h := (tr X).map F
  let B := F.obj A
  let := (tensorLeftAdjunction B Bᘁ).isRightAdjoint
  let := (tensorLeftAdjunction (ᘁB) B).isLeftAdjoint
  have : Mono (B ◁ j) := (tensorLeft B).map_mono j
  have : Epi (B ◁ p) := (tensorLeft B).map_epi p
  exact ((h.symm.of_mono_right j).of_epi_right p).symm

end Image

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {A : C} (tr : ∀ X : C, Centralizes X A)
    [MonObj A] [IsCommMonObj A]

/-- All modules over a transparent algebra are local. Their two canonical
braidings agree under the full inclusion. -/
def LocalModules.transparentEquivalence :
    letI := RightModules.braidedOfTransparent A tr
    LinearBraidedEquivalence k (LocalModules A) (RightModules A) := by
  letI := RightModules.braidedOfTransparent A tr
  let I := (IsLocalModule A).ι
  letI : I.IsEquivalence := {
    essSurj := ⟨fun M => ⟨⟨M,isLocalModule_of_centralizes M (tr M.A)⟩,⟨Iso.refl _⟩⟩⟩ }
  letI : I.Braided := { braided := fun M N =>
    (Category.id_comp _).trans (Category.comp_id _).symm }
  exact { equiv := I.asEquivalence, braided := inferInstanceAs I.Braided,
          additive := inferInstanceAs I.Additive, linear := inferInstanceAs (I.Linear k) }

variable [IsAlgClosed k] [F.Additive] [F.Linear k] (ha : IsConnectedEtaleAlgebraObject k A)
    (dom : IsDominant F) (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (dim : fusionGlobalFPDim (C := C) k / fusionFPDim k A = fusionGlobalFPDim (C := D) k)

/-- A dominant augmented functor with the correct dimension realizes the
right module category as a braided tensor category. -/
def RightModules.augmentedEquivalence :
    letI := braidedOfTransparent A tr
    LinearBraidedEquivalence k (RightModules A) D := by
  letI := braidedOfTransparent A tr
  letI := rigid k A ha.1.2
  letI := fusion k A ha
  letI := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) F).2
  let G := augmentedExtension F (Mon.mk A) χ
  let b : G.Braided := augmentedExtensionBraided F (CommMon.mk A) tr
    (dom.transparent_image F tr) χ ha.1.2
  let s := augmentedMonadAction F (Mon.mk A) χ
  letI : ((rightModuleMonad A) : C ⥤ C).Additive := inferInstanceAs (tensorRight A).Additive
  letI : G.Additive := inferInstanceAs s.extension.Additive
  letI : G.Linear k := inferInstanceAs (s.extension.Linear k)
  have gd : IsDominant G := dom.of_comp_iso (augmentedFreeIso F (Mon.mk A) χ)
  letI : G.IsEquivalence := (isEquivalence_iff_globalFPDim_of_dominant k G gd).mpr
    ((globalFPDim k A ha).trans dim)
  exact { equiv := G.asEquivalence, braided := b,
          additive := inferInstanceAs G.Additive, linear := inferInstanceAs (G.Linear k) }

/-- The same criterion stated for the local module category. -/
def LocalModules.augmentedEquivalence :
    LinearBraidedEquivalence k (LocalModules A) D := by
  letI := RightModules.braidedOfTransparent A tr
  exact (transparentEquivalence (k := k) tr).trans
    (RightModules.augmentedEquivalence F tr ha dom χ dim)

end CatLib
