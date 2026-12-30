/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:08:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.AdjunctionMates
public import CatLib.FusionCategory.DominantCondensation
public import CatLib.TensorCategory.Dominance.Vacuum
public import CatLib.FusionCategory.TransparentComparison

/-! # Monoidal comparison for dominant braided tensor functors

The equivalence realizing a dominant functor as condensation respects
the functor on free modules as a tensor functor. Its right mate
identifies the original right adjoint, with its lax monoidal structure,
with the forgetful functor under an inverse equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]

local notation "A₀" => R.mapMon.obj (Mon.trivial D)

namespace IsDominant

variable (dom : IsDominant F)
local notation "tr" => induced_transparent a
local notation "comm" => rightAdjoint_comm a (CommMon.X (CommMon.trivial D))
local notation "χ" => a.mapMon.counit.app (Mon.trivial D)

/-- The canonical comparison on free modules is monoidal. -/
theorem freeIso_monoidal :
    letI : IsCommMonObj (A₀).X := (comm)
    letI := RightModules.braidedOfTransparent (A₀).X (tr)
    NatTrans.IsMonoidal (dom.freeIso (k := k) a).hom := by
  let : IsCommMonObj (A₀).X := (comm)
  let := (adjunction_additive a).1
  let := a.isLeftAdjoint
  exact RightModules.augmentedFreeIso_monoidal F (CommMon.mk (A₀).X) (χ) (tr)
    (dom.transparent_image F (tr))

/-- For the specific equivalence obtained by augmentation, the mate of
the free comparison identifies the right adjoint with the forgetful
functor on local modules. -/
theorem augmented_forgetIso :
    letI : IsCommMonObj (A₀).X := (comm)
    letI := RightModules.braidedOfTransparent (A₀).X (tr)
    let H := dom.rightModuleEquivalence (k := k) a
    let I := LocalModules.transparentEquivalence (k := k) (A := (A₀).X) (tr)
    ∃ (e : R ≅ (H.symm.trans I.symm).equiv.functor ⋙ LocalModules.forget (A₀).X),
      e.hom.IsMonoidal := by
  let : IsCommMonObj (A₀).X := (comm)
  let := RightModules.braidedOfTransparent (A₀).X (tr)
  let H := dom.rightModuleEquivalence (k := k) a
  let I := LocalModules.transparentEquivalence (k := k) (A := (A₀).X) (tr)
  let u := dom.freeIso (k := k) a
  have : u.hom.IsMonoidal := dom.freeIso_monoidal (k := k) a
  have := RightModules.freeAdjunction_monoidal (A₀).X
  let := H.equiv.inverseMonoidal
  let := I.equiv.inverseMonoidal
  let d := (rightModuleMonad (A₀).X).adj
  exact ⟨rightMateFactor a d H.equiv I.equiv u,
    rightMateFactor_monoidal a d H.equiv I.equiv u⟩

end IsDominant
end CatLib
