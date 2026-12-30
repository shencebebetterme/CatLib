/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:43:51 +08:00
-/
module

public import CatLib.FusionCategory.TransparentDescent
public import CatLib.TensorCategory.Condensation.AugmentedFree
public import CatLib.TensorCategory.LocalModule.FreeFunctor

/-! # Free modules under transparent descent

For an augmented dominant tensor functor realizing the quotient by a
transparent algebra, both the right module equivalence and the local
module equivalence recover the original tensor functor on free modules.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {A : C} (tr : ∀ X : C, Centralizes X A)
    [MonObj A] [IsCommMonObj A]

/-- Under the inclusion of local modules, free local modules are free right modules. -/
def LocalModules.transparentFreeIso :
    letI := RightModules.braidedOfTransparent A tr
    freeOn (𝟭 C) A tr ⋙ (transparentEquivalence (k := k) tr).equiv.functor ≅
      (rightModuleMonad A).free :=
  Iso.refl _

theorem LocalModules.transparentFreeIso_monoidal :
    letI := RightModules.braidedOfTransparent A tr
    NatTrans.IsMonoidal (transparentFreeIso (k := k) tr).hom := by
  let := RightModules.braidedOfTransparent A tr
  let L := (rightModuleMonad A).free
  constructor
  · change (𝟙 _ ≫ ε L ≫ L.map (𝟙 _)) ≫ 𝟙 _ = ε L
    simp
  · intro X Y
    change (𝟙 _ ≫ μ L X Y ≫ L.map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ L X Y
    simp

variable [IsAlgClosed k] [F.Additive] [F.Linear k] (ha : IsConnectedEtaleAlgebraObject k A)
    (dom : IsDominant F) (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (dim : fusionGlobalFPDim (C := C) k / fusionFPDim k A = fusionGlobalFPDim (C := D) k)

/-- The comparison on free right modules for the descended equivalence. -/
def RightModules.augmentedEquivalenceFreeIso :
    letI := braidedOfTransparent A tr
    (rightModuleMonad A).free ⋙ (augmentedEquivalence F tr ha dom χ dim).equiv.functor ≅ F :=
  augmentedFreeIso F (Mon.mk A) χ

theorem RightModules.augmentedEquivalence_free_monoidal :
    letI := braidedOfTransparent A tr
    NatTrans.IsMonoidal (augmentedEquivalenceFreeIso F tr ha dom χ dim).hom := by
  let := braidedOfTransparent A tr
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) F).2
  exact augmentedFreeIso_monoidal F (CommMon.mk A) χ tr (dom.transparent_image F tr) ha.1.2

/-- The corresponding comparison on free local modules. -/
def LocalModules.augmentedEquivalenceFreeIso :
    freeOn (𝟭 C) A tr ⋙ (augmentedEquivalence F tr ha dom χ dim).equiv.functor ≅ F := by
  let := RightModules.braidedOfTransparent A tr
  let E := (RightModules.augmentedEquivalence F tr ha dom χ dim).equiv.functor
  exact (Functor.associator (freeOn (𝟭 C) A tr)
    (transparentEquivalence (k := k) tr).equiv.functor E).symm ≪≫
    Functor.isoWhiskerRight (transparentFreeIso (k := k) tr) E ≪≫
      RightModules.augmentedEquivalenceFreeIso F tr ha dom χ dim

theorem LocalModules.augmentedEquivalence_free_monoidal :
    NatTrans.IsMonoidal (augmentedEquivalenceFreeIso F tr ha dom χ dim).hom := by
  let := RightModules.braidedOfTransparent A tr
  have := transparentFreeIso_monoidal (k := k) tr
  have := RightModules.augmentedEquivalence_free_monoidal F tr ha dom χ dim
  let E := (RightModules.augmentedEquivalence F tr ha dom χ dim).equiv.functor
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator (freeOn (𝟭 C) A tr)
      (transparentEquivalence (k := k) tr).equiv.functor E).inv ≫
      Functor.whiskerRight (transparentFreeIso (k := k) tr).hom E ≫
        (RightModules.augmentedEquivalenceFreeIso F tr ha dom χ dim).hom))

end CatLib
