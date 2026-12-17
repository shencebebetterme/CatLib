/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:10:12 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FreeLocalEmbedding
public import CatLib.TensorCategory.Condensation.BraidedBaseChange
public import CatLib.TensorCategory.Module.RightModuleActionLinear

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

/-- Image of a local module under a braided tensor functor. -/
theorem isLocal_mapAlgebra (M : LocalModules A) :
    IsLocalModule (F.obj A) ((mapAlgebra F A).obj M.obj) := by
  have h := M.property
  change ((β_ M.obj.A A).hom ≫ (β_ A M.obj.A).hom) ≫ M.obj.a = M.obj.a at h
  rw [Category.assoc] at h
  change ((β_ (F.obj M.obj.A) (F.obj A)).hom ≫ (β_ (F.obj A) (F.obj M.obj.A)).hom) ≫
      μ F M.obj.A A ≫ F.map M.obj.a = μ F M.obj.A A ≫ F.map M.obj.a
  rw [Category.assoc, ← Functor.LaxBraided.braided_assoc, ← Functor.LaxBraided.braided_assoc,
    ← F.map_comp, ← F.map_comp, h]

/-- Base change on local modules. The carrier of the new module is the
image of the old carrier under the original functor. -/
def mapAlong : LocalModules A ⥤ LocalModules (F.obj A) :=
  (IsLocalModule (F.obj A)).lift ((IsLocalModule A).ι ⋙ mapAlgebra F A)
    (isLocal_mapAlgebra F A)

/-- Base change along an embedding remains fully faithful. -/
def mapAlongFullyFaithful (ff : F.FullyFaithful) : (mapAlong F A).FullyFaithful :=
  let q := mapAlgebraFullyFaithful F A ff
  { preimage := fun f => (IsLocalModule A).homMk (q.preimage f.hom)
    map_preimage := fun f => ObjectProperty.hom_ext _ (q.map_preimage f.hom)
    preimage_map := fun f => ObjectProperty.hom_ext _ (q.preimage_map f.hom) }

section
variable (k : Type*) [Field k] [Preadditive C] [Preadditive D]
    [MonoidalPreadditive C] [MonoidalPreadditive D]
    [Linear k C] [Linear k D] [MonoidalLinear k C] [MonoidalLinear k D]

instance mapAlongAdditive [F.Additive] : (mapAlong F A).Additive where
  map_add := by
    intro X Y f g
    exact ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext (F.map_add (f := f.hom.f) (g := g.hom.f)))

instance mapAlongLinear [F.Linear k] : (mapAlong F A).Linear k where
  map_smul := by
    intro X Y f a
    exact ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext (F.map_smul a f.hom.f))

end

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
@[instance_reducible] def mapAlongBraided : (mapAlong F A).Braided := by
  letI := mapAlgebraMonoidal F A
  let m : (mapAlong F A).Monoidal :=
    monoidalLift (IsLocalModule (F.obj A)) ((IsLocalModule A).ι ⋙ mapAlgebra F A)
      (isLocal_mapAlgebra F A)
  refine { toMonoidal := m, braided := ?_ }
  let G := mapAlong F A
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
