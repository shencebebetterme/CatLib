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
public import CatLib.TensorCategory.Dominance.Vacuum
public import CatLib.FusionCategory.DominantTriangle
public import CatLib.TensorCategory.FaithfulOfFusion
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Realizing a dominant braided tensor functor as condensation

Let `F : C ⥤ D` be dominant and let `R` be its right adjoint. The
algebra `R(𝟙)` is commutative and transparent. The canonical
character of its image given by the counit recovers `D` as the braided
category of modules over any field, and the free module functor realizes
`F`. Over an algebraically closed field of characteristic zero the
induced algebra is also connected étale.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D]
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
local notation "comm" => rightAdjoint_comm a (CommMon.X (CommMon.trivial D))
local notation "χ" => a.mapMon.counit.app (Mon.trivial D)

/-- The target is the category of right modules over the induced unit
with its canonical transparent braiding. -/
def rightModuleEquivalence :
    letI : IsCommMonObj (A₀).X := (comm)
    letI := RightModules.braidedOfTransparent (A₀).X (tr)
    LinearBraidedEquivalence k (RightModules (A₀).X) D := by
  letI : IsCommMonObj (A₀).X := (comm)
  letI := (adjunction_additive a).1
  let := a.isLeftAdjoint
  let := RightModules.braidedOfTransparent (A₀).X (tr)
  let T := rightModuleMonad (A₀).X
  let G := RightModules.augmentedExtension F (A₀) (χ)
  let b : G.Braided := RightModules.augmentedExtensionBraided F (CommMon.mk (A₀).X) (tr)
    (dom.transparent_image F (tr)) (χ)
  let s := RightModules.augmentedMonadAction F (A₀) (χ)
  let : (T : C ⥤ C).Additive := inferInstanceAs (tensorRight (A₀).X).Additive
  let : G.Additive := inferInstanceAs s.extension.Additive
  let : G.Linear k := inferInstanceAs (s.extension.Linear k)
  -- The right-adjoint comparison identifies free modules with the given
  -- image objects. The augmented functor therefore fixes these generators.
  have : G.IsEquivalence := by
    obtain ⟨E,i,_⟩ := dom.exists_forgetIso (k := k) a
    let K := E.trans (LocalModules.transparentEquivalence (k := k) (A := (A₀).X) (tr))
    let r : R ≅ K.equiv.functor ⋙ T.forget := i
    let j := (a.ofNatIsoRight r).leftAdjointUniq (T.adj.comp K.equiv.symm.toAdjunction)
    let := AdmitsFusion.ofExisting k D
    let := FusionCategory.simpleUnit (C := D) k
    let := TensorCategory.faithful_of_isFusion k (K.equiv.functor ⋙ G) (id_nonzero _)
    have : (K.equiv.functor ⋙ G).IsEquivalence :=
      dom.isEquivalence_of_fixed_images k (IsMultifusionCategory.semisimple k) fun X =>
        ⟨G.mapIso (K.equiv.functor.mapIso (j.app X) ≪≫ K.equiv.counitIso.app (T.free.obj X)) ≪≫
          (RightModules.augmentedFreeIso F (A₀) (χ)).app X⟩
    exact Functor.isEquivalence_of_comp_left K.equiv.functor G
  exact { equiv := G.asEquivalence, braided := b,
          additive := inferInstanceAs G.Additive, linear := inferInstanceAs (G.Linear k) }

/-- The target is equivalently the category of local modules. -/
def localModuleEquivalence :
    letI : IsCommMonObj (A₀).X := (comm)
    LinearBraidedEquivalence k (LocalModules (A₀).X) D := by
  letI : IsCommMonObj (A₀).X := (comm)
  letI := RightModules.braidedOfTransparent (A₀).X (tr)
  exact (LocalModules.transparentEquivalence (k := k) (A := (A₀).X) (tr)).trans
    (dom.rightModuleEquivalence (k := k) a)

/-- On free modules the equivalence agrees naturally with the given functor. -/
def freeIso :
    letI : IsCommMonObj (A₀).X := (comm)
    letI := RightModules.braidedOfTransparent (A₀).X (tr)
    (rightModuleMonad (A₀).X).free ⋙ (dom.rightModuleEquivalence (k := k) a).equiv.functor ≅ F :=
  RightModules.augmentedFreeIso F (A₀) (χ)

end IsDominant
end CatLib
