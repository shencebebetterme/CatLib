/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:06:32 +08:00
-/
module

public import CatLib.TensorCategory.Center.FiniteInducedModules
public import CatLib.TensorCategory.Center.Dimension
public import CatLib.TensorCategory.Condensation.BraidedBaseChange
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Module.RightModuleActionLinear

/-! # The central algebra transported by an equivalence of centers

These constructions, used in EGNO 8.12.3, work in finite tensor categories
without semisimplicity. The relative tensor uses the inverse braiding.
-/

@[expose] public section
noncomputable section

namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
  [FiniteTensorCategory k B] [FiniteTensorCategory k C]
  {I : B ⥤ Center B} (a : Center.forget B ⊣ I) (E : LinearBraidedEquivalence k (Center B) (Center C))
attribute [local instance] FusionCenter.centerRigid

/-- Transport of the induced unit as a monoid object. -/
abbrev transportedAlgebra : Mon (Center C) := E.equiv.functor.mapMon.obj (TensorFunctor.inducedUnitAlgebra a)

local notation "A" => Mon.X (TensorFunctor.inducedUnitAlgebra a)
local notation "L" => transportedAlgebra a E
local instance : IsCommMonObj (L).X := (E.equiv.functor.mapCommMon.obj (CommMon.mk (A))).comm

/-- Each V is sent to E(I(V)) with its transported right action. -/
def transportedAlgebraModules : B ≌ RightModules (L).X :=
  (inducedModulesEquivalence k a).trans (RightModules.mapAlgebra E.equiv.functor (A)).asEquivalence

instance : (transportedAlgebraModules a E).functor.Linear k :=
  inferInstanceAs (((inducedModulesEquivalence k a).functor ⋙ RightModules.mapAlgebra E.equiv.functor (A)).Linear k)

/-- The identification with modules over the transported central algebra respects tensor products. -/
@[instance_reducible] def transportedAlgebraModulesMonoidal :
    letI := RightModules.negativeMonoidal (L).X
    (transportedAlgebraModules a E).functor.Monoidal := by
  let F := E.equiv.functor
  let R := (A)
  letI : MonObj R := (TensorFunctor.inducedUnitAlgebra a).mon
  letI : IsCommMonObj R := inferInstanceAs (IsCommMonObj (A))
  letI : IsCommMonObj (F.obj R) := (F.mapCommMon.obj (CommMon.mk R)).comm
  letI := RightModules.negativeMonoidal R
  letI := RightModules.negativeMonoidal (F.obj R)
  letI := inducedModulesEquivalenceMonoidal k a
  letI := RightModules.mapAlgebraNegativeMonoidal F R
  exact inferInstanceAs (((inducedModulesEquivalence k a).functor ⋙ RightModules.mapAlgebra F R).Monoidal)

/-- The dimension argument in Ostrik–Utiralova, Corollary 5.14 (corrected
proof of EGNO 8.12.3). An embedding into the canonical algebra of a second
realization of the center is automatically an isomorphism. -/
theorem isIso_of_mono_transportedAlgebra {J : C ⥤ Center C} (b : Center.forget C ⊣ J)
    (f : (L) ⟶ TensorFunctor.inducedUnitAlgebra b) [Mono f.hom] : IsIso f := by
  let := finiteTensor k C
  let := finiteTensor k B
  let F := E.equiv.functor
  let : IsTensorFunctor k F := { exactSeq := fun _ hs => hs.map_of_exact _ }
  have h : FiniteTensorCategory.fpDim k (L).X =
      FiniteTensorCategory.fpDim k (J.obj (𝟙_ C)) :=
    ((IsTensorFunctor.toQuasiTensorStructure k F).finiteFPDim_map k (I.obj (𝟙_ B))).trans <|
      (fpDim_induction_unit k a).trans <|
        (globalFPDim_of_center_equivalence k E.equiv).trans (fpDim_induction_unit k b).symm
  let : IsIso ((Mon.forget (Center C)).map f) := FiniteTensorCategory.isIso_of_mono_of_fpDim_eq k f.hom h
  exact isIso_of_reflects_iso f (Mon.forget _)

end CatLib.CentralEnd
