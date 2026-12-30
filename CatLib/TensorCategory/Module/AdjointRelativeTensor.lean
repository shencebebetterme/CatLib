/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:53:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.AdjointImage
public import CatLib.TensorCategory.Module.ImageRelativeTensor
public import CatLib.TensorCategory.Module.FreeRelativeTensor

/-! # Relative tensor products and right adjoints

Let `F` be strong monoidal with right adjoint `R`. The canonical comparison
`R(M) ⊗_{R(A)} R(P) ⟶ R(M ⊗_A P)` is invertible on free modules generated
by image objects by the projection formula. If `R` preserves and reflects
coequalizers, a presentation by these modules proves the general case.
No braiding is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.tensorByBimodule
open AdjunctionRetracts CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorFunctor Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R)
  [a.IsMonoidal] [ProjectionFormula a] {A B : Mon D} (P : Bimod A B)

local notation "J" => RightModules.laxImage R A
local notation "S" => rightModuleMonad (Mon.X (R.mapMon.obj A))
local notation "T" => rightModuleMonad A.X
local notation "RP" => Bimodule.mapObj R P
local notation "U" => Monad.forget (rightModuleMonad (Mon.X (R.mapMon.obj B)))
include a

theorem imageHom_free_isIso (X : C) :
    IsIso (imageHom R P ((T).free.obj (F.obj X))) := by
  let := RightModules.freeComparison_isIso a A X
  let g := asIso (freeComparison (J) (S).adj (a.comp (T).adj) X)
  let m := (tensorByBimodule (RP)).mapIso g
  let f := imageHom R P ((T).free.obj (F.obj X))
  let h := freeTensorIso (RP) X ≪≫ m
  suffices IsIso ((U).map f) from isIso_of_reflects_iso f (U)
  have cmp : IsIso ((U).map h.hom ≫ (U).map f) := by
    change IsIso (((freeTensorIso (RP) X).hom.f ≫
      ((tensorByBimodule (RP)).map g.hom).f) ≫ f.f)
    rw [freeTensorIso_hom, Category.assoc, Category.assoc, π_map_assoc]
    dsimp only [f, g, asIso_hom]
    erw [π_imageHom R P ((T).free.obj (F.obj X)), ← comp_whiskerRight_assoc]
    have unit := freeComparison_unit (J) (S).adj (a.comp (T).adj) X
    rw [Monad.adj_unit] at unit
    erw [unit, Adjunction.comp_unit_app, Monad.adj_unit,
      comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← R.map_comp, ← Category.assoc,
      ← MonoidalEM.left_eq]
    let := free_isIso P (F.obj X)
    infer_instance
  exact IsIso.of_isIso_comp_left ((U).map h.hom) ((U).map f)

/-- A right adjoint satisfying the projection formula and preserving and
reflecting coequalizers commutes with tensoring over an arbitrary algebra. -/
theorem imageHom_isIso [PreservesColimitsOfShape WalkingParallelPair R]
    [ReflectsColimitsOfShape WalkingParallelPair R] (M : RightModules A.X) :
    IsIso (imageHom R P M) := by
  let := RightModules.preservesColimitsOfShape_laxImage (R := R) A WalkingParallelPair
  let := RightModules.preservesColimitsOfShape_laxImage (R := R) B WalkingParallelPair
  let : PreservesColimitsOfShape WalkingParallelPair ((T) : D ⥤ D) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (tensorRight A.X))
  let : ReflectsColimitsOfShape WalkingParallelPair ((T).forget ⋙ R) := inferInstance
  exact MonadAlgebras.isIso_app_of_free (a.comp (T).adj) (imageComparison R P)
    (fun X => imageHom_free_isIso a P X) M

end CatLib.tensorByBimodule
