/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:20:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coend
public import CatLib.TensorCategory.Basic
public import CatLib.TensorCategory.DeligneMultiplication
import CatLib.CategoryTheory.Abelian.FiniteRex
import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint

/-! # Existence of centralizers over any field

In a finite multiring category, the functor sending Z to B(-) ⊗ Z is
left exact as a functor to Rex. Test this on a projective generator, since
the inclusion of Rex in the full functor category need not preserve kernels.
Its left adjoint applied to A represents natural families A → B(-) ⊗ Z.
This also constructs the central coends without a choice of simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory Limits MonoidalCategory ProjectiveEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable (k : Type*) [Field k] {D C : Type*} [Category.{v} D] [Category.{v} C]
  [Abelian D] [Linear k D] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]

/-- Tensor the values of a right exact functor on the right. -/
def familyTarget (B : RightExactLinearFunctor k D C) : C ⥤ RightExactLinearFunctor k D C :=
  (rightExactLinear k D C).lift
    (tensoringRight C ⋙ (Functor.whiskeringLeft D C C).obj B.obj) fun Z => by
      let : PreservesFiniteColimits B.obj := B.property.1
      let : B.obj.Linear k := B.property.2
      let : PreservesFiniteColimits (tensorRight Z) :=
        (MultiringCategory.tensorRight_rex k Z).1
      change rightExactLinear k D C (B.obj ⋙ tensorRight Z)
      exact ⟨inferInstanceAs (PreservesFiniteColimits (B.obj ⋙ tensorRight Z)), inferInstance⟩

variable (B : RightExactLinearFunctor k D C)

instance familyTarget_additive : (familyTarget k B).Additive where
  map_add {X Y} f g := by
    ext W
    exact MonoidalPreadditive.whiskerLeft_add f g

instance familyTarget_linear : (familyTarget k B).Linear k where
  map_smul {X Y} f r := by
    ext W
    exact MonoidalLinear.whiskerLeft_smul (B.obj.obj W) r f

variable [FiniteAbelianCategory k D] [FiniteAbelianCategory k C]

theorem familyTarget_rightAdjoint : (familyTarget k B).IsRightAdjoint := by
  let := ProjectiveEvaluation.abelian k D C
  let := ProjectiveEvaluation.finiteAbelian k D C
  obtain ⟨P, _, hp⟩ := FiniteAbelianCategory.exists_projective_separator (C := D) k
  let := (adj k C P).isRightAdjoint
  let := reflects k (N := C) P hp
  let : ReflectsFiniteLimits (ev k C P) :=
    ⟨fun _ _ _ => reflectsLimitsOfShape_of_reflectsIsomorphisms⟩
  let : PreservesFiniteLimits (familyTarget k B ⋙ ev k C P) := by
    change PreservesFiniteLimits (tensorLeft (B.obj.obj P))
    apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
    intro S h
    have e := MultiringCategory.exact_left (k := k) (B.obj.obj P) S h
    exact ⟨e.exact, e.mono_f⟩
  let := preservesFiniteLimits_of_reflects_of_preserves (familyTarget k B) (ev k C P)
  exact FiniteLeftAdjoint.isRightAdjoint k (familyTarget k B)

/-- Corepresent natural families between right exact linear functors. -/
def universalRex (A B : RightExactLinearFunctor k D C) : Universal A.obj B.obj := by
  letI := familyTarget_rightAdjoint k B
  let a := Adjunction.ofIsRightAdjoint (familyTarget k B)
  refine ⟨(familyTarget k B).leftAdjoint.obj A, (a.unit.app A).hom, fun N => ?_⟩
  let e := (a.homEquiv A N).trans (rightExactLinear k D C).fullyFaithfulι.homEquiv
  suffices Family.post (B := B.obj) (N := N) (A := A.obj) (a.unit.app A).hom = e by
    rw [this]
    exact e.bijective
  funext f
  change _ = (a.homEquiv A N f).hom
  rw [Adjunction.homEquiv_apply]
  rfl

/-- Every right exact linear endofunctor is centralizable. -/
def centralizerRex (T : RightExactLinearFunctor k C C) : Centralizer T.obj :=
  fun X => universalRex k ⟨tensorLeft X, MultiringCategory.tensorLeft_rex k X⟩ T

def identityCentralizer (k : Type*) [Field k] (C : Type*) [Category* C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MultiringCategory k C] : Centralizer (𝟭 C) :=
  centralizerRex k ⟨𝟭 C, inferInstanceAs (PreservesFiniteColimits (𝟭 C)), inferInstance⟩

theorem hasCoendRex [RightRigidCategory C] (A B : RightExactLinearFunctor k D C) :
    HasCoend (integrand A.obj B.obj) :=
  coend_iff.mp ⟨universalRex k A B⟩

theorem hasCentralCoends [RightRigidCategory C] (T : RightExactLinearFunctor k C C) (X : C) :
    HasCoend (integrand (tensorLeft X) T.obj) :=
  coend_iff.mp ⟨centralizerRex k T X⟩

end CatLib.HopfDouble

namespace CatLib.FusionCenter
open CategoryTheory Limits

/-- The ordinary coend exists over an arbitrary field, in any universes. -/
theorem hasCoend_of_finiteTensor (k : Type*) [Field k] (C : Type*) [Category* C]
    [FiniteMultitensorCategory k C] :
    HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C)) := by
  let A : RightExactLinearFunctor k C C :=
    ⟨𝟭 C, inferInstanceAs (PreservesFiniteColimits (𝟭 C)), inferInstance⟩
  exact HopfDouble.hasCoendRex k A A

end CatLib.FusionCenter
