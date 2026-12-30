/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:00:34 +08:00
-/
module

public import CatLib.FusionCategory.CondensableVacuum
public import CatLib.FusionCategory.Dimension.RightAdjoint
public import CatLib.FusionCategory.EtaleAdjoint
public import CatLib.FusionCategory.TransparentDescent
public import CatLib.TensorCategory.BraidedAdjunction

/-! # Realizing a dominant braided tensor functor as condensation

Let `F : C ⥤ D` be dominant and let `R` be its right adjoint. The
algebra `R(𝟙)` is connected étale and transparent. The canonical
character of its image given by the counit recovers `D` as the braided
category of modules, and the free module functor realizes `F`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]

local notation "A₀" => R.mapMon.obj (Mon.trivial D)

include a in
/-- For a braided tensor functor, the induced unit is connected étale. -/
theorem TensorFunctor.induced_condensable :
    IsConnectedEtaleAlgebraObject k (A₀).X :=
  (CondensableAlgebraClass.vacuum k D).rightAdjoint a

namespace IsDominant

variable (dom : IsDominant F)
local notation "tr" => induced_transparent a
local notation "ha" => induced_condensable (k := k) a
local notation "χ" => a.mapMon.counit.app (Mon.trivial D)

/-- The target is the category of right modules over the induced unit
with its canonical transparent braiding. -/
def rightModuleEquivalence :
    letI := (ha).1.1
    letI := RightModules.braidedOfTransparent (A₀).X (tr)
    LinearBraidedEquivalence k (RightModules (A₀).X) D := by
  letI := (ha).1.1
  letI := (adjunction_additive a).1
  exact RightModules.augmentedEquivalence F (A := (A₀).X) (tr) (ha) dom (χ)
    (dom.fusionGlobalFPDim_div_induced k a)

/-- The target is equivalently the category of local modules. -/
def localModuleEquivalence :
    letI := (ha).1.1
    LinearBraidedEquivalence k (LocalModules (A₀).X) D := by
  letI := (ha).1.1
  letI := (adjunction_additive a).1
  exact LocalModules.augmentedEquivalence F (A := (A₀).X) (tr) (ha) dom (χ)
    (dom.fusionGlobalFPDim_div_induced k a)

/-- On free modules the equivalence agrees naturally with the given functor. -/
def freeIso :
    letI := (ha).1.1
    letI := RightModules.braidedOfTransparent (A₀).X (tr)
    (rightModuleMonad (A₀).X).free ⋙ (dom.rightModuleEquivalence (k := k) a).equiv.functor ≅ F :=
  RightModules.augmentedFreeIso F (A₀) (χ)

end IsDominant
end CatLib
