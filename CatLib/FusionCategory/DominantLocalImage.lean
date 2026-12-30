/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:06:53 +08:00
-/
module

public import CatLib.FusionCategory.DominantModuleImage
public import CatLib.TensorCategory.LocalModule.AdjointMap

/-! # The right adjoint as a braided equivalence on local modules -/

@[expose] public section
noncomputable section
namespace CatLib.IsDominant

open CategoryTheory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)
    {B : D} [MonObj B] (h : IsEtaleAlgebraObject B)

/-- For any étale algebra in the target, the given right adjoint restricts
to a linear braided equivalence on local modules. -/
def localModuleImage :
    letI := h.1
    letI := (h.rightAdjoint (k := k) a).1
    LinearBraidedEquivalence k (LocalModules B)
      (LocalModules (R.mapMon.obj (Mon.mk B)).X) := by
  letI := h.1
  letI := (h.rightAdjoint (k := k) a).1
  letI := laxBraidedRightAdjoint a
  letI := a.isRightAdjoint
  letI := R.additive_of_preserves_binary_products
  letI := linearRight k a
  letI := LocalModules.map_isEquivalence_of_adjoint a (dom.exists_retract k)
    h.2 (h.rightAdjoint_separable (k := k) a)
  exact {
    equiv := (LocalModules.map R B).asEquivalence
    braided := LocalModules.mapBraidedOfAdjoint a (dom.exists_retract k) h.2
    additive := LocalModules.map_additive R B
    linear := LocalModules.map_linear R B k }

/-- The comparison with the original right adjoint is the identity
on underlying objects. -/
def localModuleImageForgetIso :
    letI := h.1
    letI := (h.rightAdjoint (k := k) a).1
    LocalModules.forget B ⋙ R ≅
      (dom.localModuleImage (k := k) a h).equiv.functor ⋙
        LocalModules.forget (R.mapMon.obj (Mon.mk B)).X := by
  letI := laxBraidedRightAdjoint a
  exact LocalModules.mapForgetIso R B

theorem localModuleImageForgetIso_monoidal :
    letI := h.1
    letI := (h.rightAdjoint (k := k) a).1
    NatTrans.IsMonoidal (dom.localModuleImageForgetIso (k := k) a h).hom := by
  let := h.1
  let := (h.rightAdjoint (k := k) a).1
  let := laxBraidedRightAdjoint a
  let : (RightModules.laxImage R (Mon.mk B)).Monoidal :=
    RightModules.laxImageMonoidalOfAdjoint a (CommMon.mk B) (dom.exists_retract k) h.2
  exact LocalModules.mapForgetIso_monoidal R B (LocalModules.isLaxLift_of_moduleTensorator R B
    fun M N => inferInstanceAs
      (IsIso (Functor.LaxMonoidal.μ (RightModules.laxImage R (Mon.mk B)) M.obj N.obj)))

end CatLib.IsDominant
