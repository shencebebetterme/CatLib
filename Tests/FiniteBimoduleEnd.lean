/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:55:00 +08:00
-/
import CatLib.TensorCategory.Module.FiniteBimoduleCentralExact
import CatLib.TensorCategory.Module.RegularCenterPair
import CatLib.TensorCategory.Module.FiniteBimoduleCentralComparison

open CatLib CategoryTheory MonoidalCategory Limits
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual

universe v
variable {k : Type*} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{v,v} k C D)

example : FiniteAbelianCategory k M.endCat := M.finiteEnd
example : MonoidalLinear k M.endCat := inferInstance
example (X : M.endCat) :
    PreservesFiniteColimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorRight X) :=
  M.endTensor_rightExact X

#print axioms CatLib.FiniteBimoduleCategory.finiteEnd
#print axioms CatLib.FiniteBimoduleCategory.endTensor_rightExact

attribute [local instance] FiniteBimoduleCategory.endAbelian

example : FiniteAbelianCategory k (RightExactBimoduleFunctor k C D M.carrier M.carrier) :=
  M.finiteRightExact

example (X : RightExactBimoduleFunctor k C D M.carrier M.carrier) :
    PreservesFiniteColimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorRight X) :=
  M.composition_rightExact X

example : letI := reverseBraiding (Center C)
          TensorCategory.IsProdBraided M.centerPair := M.centerPair_braided

variable (N : FiniteBimoduleCategory.{v,v} k C D)
    (T : BimoduleFunctor C D M.carrier N.carrier) [T.toFunctor.IsEquivalence]

example : ∃ F : M.endCat ⥤ N.endCat, F.IsEquivalence ∧ F.Additive ∧ F.Linear k ∧
    Nonempty F.Monoidal :=
  ⟨FiniteBimoduleCategory.conjugate T, inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩⟩

#print axioms CatLib.FiniteBimoduleCategory.finiteRightExact
#print axioms CatLib.FiniteBimoduleCategory.composition_rightExact
#print axioms CatLib.FiniteBimoduleCategory.centerPair_braided
#print axioms CatLib.FiniteBimoduleCategory.conjugate

example (Y : Center D) : IsRightExactLinear k (Prod.sectL _ Y ⋙ M.centerPair) :=
  M.centerPair_left Y

example (X : Center C) : IsRightExactLinear k (Prod.sectR X _ ⋙ M.centerPair) :=
  M.centerPair_right X

example : MonoidallyIsomorphic N.centerPair
    (M.centerPair ⋙ FusionCenter.mapEquivalence (FiniteBimoduleCategory.conjugate T)) :=
  FiniteBimoduleCategory.centerPair_compare T

#print axioms CatLib.FiniteBimoduleCategory.centerPair_compare
#print axioms CatLib.FiniteBimoduleCategory.centerPair_left
#print axioms CatLib.FiniteBimoduleCategory.centerPair_right

open CatLib.FiniteBimoduleCategory

example (C : Type*) [Category* C] [FiniteMultitensorCategory k C] :
    ∃ K : Center C ⥤ (regular k C).endCat, K.Additive ∧ K.Linear k ∧
      ∃ (_ : K.Monoidal), ∃ (_ : K.IsEquivalence),
        MonoidallyIsomorphic (regular k C).centerPair
          (((FusionCenter.reverseBraided (A := Center C)).prod (Center.ofBraided (Center C)) ⋙
            tensor (Center (Center C))) ⋙ FusionCenter.mapEquivalence K) :=
  ⟨(regular k C).centerRight ⋙ Center.forget _, inferInstance, inferInstance,
    inferInstance, inferInstance, regular_centerPair k C⟩

#print axioms CatLib.FiniteBimoduleCategory.regular_centerPair
