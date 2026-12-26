/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A semisimple C*-tensor category with a monoidal auto-equivalence that is not isomorphic to a
unitary one.
-/
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge.Properties
public import CatLib.Models.GradedVec.Scalar.CStarPositive
public import CatLib.Models.GradedVec.Scalar.PositiveTwist
public import CatLib.Models.GradedVec.Scalar.Simples

@[expose] public section
open CatLib
/-!
# The positive factor of the polar decomposition cannot be omitted

The category of finite-dimensional `ℤ × ℤ`-graded Hilbert spaces is a semisimple C*-tensor
category with duals, simple unit and infinitely many simple objects, and its twist by the
positive 2-cocycle `exp (a₁ b₂)` is a linear monoidal auto-equivalence that is not monoidally
isomorphic to a unitary monoidal equivalence
(`CatLib.TensorCategory.exists_semisimpleCStarTensor_equivalence_not_unitary`).
-/

universe v

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

variable {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G ℂˣ)

/-- For every group, `Vec_G^ω` over the complex numbers is a semisimple C*-category. -/
theorem isSemisimpleCStarCategory : IsSemisimpleCStarCategory (VecG ℂ ω) :=
  have := isTensor (k := ℂ) (ω := ω)
  have := isSemisimple ω
  have := isCStarCat ω
  IsSemisimpleCStarCategory.of_isCStarCat _

/-- For every group and every 3-cocycle of absolute value one, `Vec_G^ω` over the complex
numbers is a C*-tensor category. -/
theorem isCStarTensorCategory [IsUnitaryCocycle ω] : IsCStarTensorCategory (VecG ℂ ω) :=
  { (isSemisimpleCStarCategory ω).toAdmitsCStarNorm with
    monoidalPreadditive := inferInstance
    monoidalLinear := inferInstance
    tensor_dagger := adjoint_tensorHom
    associator_unitary := adjoint_associator_hom
    leftUnitor_unitary := adjoint_leftUnitor_hom
    rightUnitor_unitary := adjoint_rightUnitor_hom }

end VecG

open VecG in
/-- Some semisimple C*-tensor category with duals, simple unit and infinitely many simple objects
has a linear monoidal auto-equivalence that is monoidally isomorphic to no unitary monoidal
equivalence. -/
theorem exists_semisimpleCStarTensor_equivalence_not_unitary :
    ∃ (C' : Type 1) (_ : Category.{0} C') (_ : Preadditive C') (_ : Linear ℂ C')
      (_ : MonoidalCategory C') (_ : DaggerCategory C') (_ : DaggerLinear C'),
      IsCStarTensorCategory C' ∧ IsSemisimpleCStarCategory C' ∧ AdmitsTensor ℂ C' ∧
        Infinite (SimpleClass C') ∧
        ∃ (F : C' ⥤ C') (_ : F.Monoidal), IsFaithfulExactLinear ℂ F ∧ F.IsEquivalence ∧
          ∀ (G : C' ⥤ C') [G.Monoidal] (η : F ≅ G),
            IsUnitaryMonoidalEquivalence G → ¬ NatTrans.IsMonoidal η.hom := by
  let := relabelMonoidal latticeTwist latticeTwist_cocycle
  refine ⟨VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, isCStarTensorCategory 1,
    isSemisimpleCStarCategory 1, isTensor, ?_, relabel 1, inferInstance,
    IsFaithfulExactLinear.of_isEquivalence _, inferInstance, ?_⟩
  · exact Infinite.of_injective _ (simpleClassEquiv ℂ _).injective
  · intro G _ η hG
    exact not_iso_isUnitaryMonoidalFunctor_latticeTwist G hG.2.2.2.1 η

end CatLib.TensorCategory
