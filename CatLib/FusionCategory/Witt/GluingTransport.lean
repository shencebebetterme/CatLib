/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:10:12 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FreeLocalEmbedding
public import CatLib.TensorCategory.Condensation.BraidedBaseChange
public import CatLib.TensorCategory.Module.RightModuleActionLinear
public import CatLib.TensorCategory.LocalModule.Map

/-! # Local modules under a braided tensor embedding

A braided functor sends local actions to local actions. If it preserves
coequalizers, the resulting functor between local module categories is
strong braided. We also record the mixed centralization of a free local
module and a local module when their generator and carrier centralize.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory BraidedCategory Limits RightModules
open Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (A : C) [MonObj A]

/-- Base change along an embedding remains fully faithful. -/
def mapFullyFaithful (ff : F.FullyFaithful) : (LocalModules.map F A).FullyFaithful := by
  let := ff.full
  let := ff.faithful
  exact Functor.FullyFaithful.ofFullyFaithful _

variable [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- Detecting centralization on the free generator suffices, since inserting
the generator and then passing to the relative tensor product is invertible. -/
theorem free_centralizes (X : C) (hX : Centralizes X A) (N : LocalModules A)
    (h : Centralizes X N.obj.A) :
    Centralizes (⟨(rightModuleMonad A).free.obj X, (isLocalModule_free_iff A X).mpr hX⟩ :
      LocalModules A) N := by
  let M : LocalModules A :=
    ⟨(rightModuleMonad A).free.obj X, (isLocalModule_free_iff A X).mpr hX⟩
  let e := (rightModuleMonad A).forget.mapIso (freeTensorIso A X N.obj)
  have i : e.hom = (rightModuleMonad A).η.app X ▷ N.obj.A ≫ tensorQuotient M.obj N.obj :=
    freeTensorIso_hom A X N.obj
  apply (forget A).map_injective
  apply (cancel_epi e.hom).mp
  change e.hom ≫ (forget A).map ((β_ M N).hom ≫ (β_ N M).hom) =
    e.hom ≫ (forget A).map (𝟙 (M ⊗ N))
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Functor.map_comp, i, Category.assoc,
    quotient_braiding_assoc,quotient_braiding]
  change (β_ X N.obj.A).hom ≫ (β_ N.obj.A X).hom = 𝟙 _ at h
  erw [braiding_naturality_left_assoc,braiding_naturality_right_assoc,
    ← Category.assoc,h,Category.id_comp]

variable [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [PreservesColimitsOfShape WalkingParallelPair F]
local instance imageComm : IsCommMonObj (F.obj A) := (F.mapCommMon.obj (CommMon.mk A)).comm

/-- The balanced tensorator for the image functor respects the descended
braidings, by the quotient formulas on both sides. -/
@[instance_reducible] def mapBraidedOfPreservesCoequalizers : (LocalModules.map F A).Braided := by
  letI := mapAlgebraMonoidal F A
  let m : (LocalModules.map F A).Monoidal :=
    monoidalLift (IsLocalModule (F.obj A)) ((IsLocalModule A).ι ⋙ mapAlgebra F A)
      (isLocalModule_map F A)
  refine { toMonoidal := m, braided := ?_ }
  let G := LocalModules.map F A
  have μeq (M N : LocalModules A) :
      (μ G M N).hom = laxImageTensorator F (CommMon.mk A) M.obj N.obj := by
    change μ (mapAlgebra F A) M.obj N.obj ≫ (mapAlgebra F A).map (𝟙 (M.obj ⊗ N.obj)) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  let U := forget (F.obj A)
  have comparison (M N : LocalModules A) :
      tensorQuotient (G.obj M).obj (G.obj N).obj ≫ U.map (μ G M N) =
        μ F M.obj.A N.obj.A ≫ F.map (tensorQuotient M.obj N.obj) := by
    change _ ≫ (μ G M N).hom.f = _
    rw [μeq]
    exact quotient_laxImageTensorator F (CommMon.mk A) M.obj N.obj
  intro M N
  apply U.map_injective
  apply (cancel_epi (tensorQuotient (G.obj M).obj (G.obj N).obj)).mp
  rw [U.map_comp,U.map_comp,← Category.assoc,comparison]
  change _ ≫ F.map ((forget A).map (β_ M N).hom) =
    _ ≫ (forget (F.obj A)).map (β_ (G.obj M) (G.obj N)).hom ≫ U.map (μ G N M)
  erw [Category.assoc, ← F.map_comp, quotient_braiding A, F.map_comp,
    Functor.LaxBraided.braided_assoc, quotient_braiding_assoc (F.obj A), comparison]
  rfl

end CatLib.LocalModules
