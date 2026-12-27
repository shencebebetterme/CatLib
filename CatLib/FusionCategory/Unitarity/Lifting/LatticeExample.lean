/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:36:32 +08:00
-/
module
/-
A semisimple C*-tensor category with a monoidal auto-equivalence that is not isomorphic to a
unitary one.
-/
public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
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

variable {G : Type v} [Group G] (ω : CatLib.associatorCocycles G ℂˣ)

/-- For every group, `Vec_G^ω` over the complex numbers is a semisimple C*-category. -/
theorem isSemisimpleCStarCategory : IsSemisimpleCStarCategory (VecG ℂ ω) :=
  have := isTensor (k := ℂ) (ω := ω)
  have := isSemisimple ω
  have := isCStarCat ω
  IsSemisimpleCStarCategory.of_isCStarCat _

/-- For every group and every 3-cocycle of absolute value one, `Vec_G^ω` over the complex
numbers is a C*-tensor category. -/
theorem isCStarTensorCategory [IsUnitaryCocycle ω] : IsCStarTensorCategory (VecG ℂ ω) :=
  have := isSemisimpleCStarCategory ω
  letI : UnitaryMonoidalCategory (VecG ℂ ω) :=
    { tensor_dagger := adjoint_tensorHom
      associator_unitary := adjoint_associator_hom
      leftUnitor_unitary := adjoint_leftUnitor_hom
      rightUnitor_unitary := adjoint_rightUnitor_hom }
  IsCStarTensorCategory.ofExisting _

/-- Choose operator norms without changing the adjoint on homogeneous matrices. -/
noncomputable abbrev matrixCStar : CStarCategory (VecG ℂ ω) :=
  have := isSemisimpleCStarCategory ω
  AdmitsCStarNorm.toCStarCategory _

/-- The original tensor is unitary for the chosen norms. -/
theorem matrixMonoidal [IsUnitaryCocycle ω] :
    @UnitaryMonoidalCategory (VecG ℂ ω) _ _ (matrixCStar ω).toDaggerCategory :=
  (isCStarTensorCategory ω).toUnitaryMonoidalCategory

/-- Polar factorization on graded spaces needs no finiteness assumption on `G`. -/
theorem polar [IsUnitaryCocycle ω] (F : VecG ℂ ω ⥤ VecG ℂ ω) [F.Monoidal] [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ] :
    letI := matrixCStar ω
    Unitary.HasPolarFactorization F := by
  let := matrixCStar ω
  let := matrixMonoidal ω
  have := isSemisimpleCStarCategory ω
  exact Unitary.semisimple_polar (IsSemisimpleCStarCategory.semisimpleDagger _) F

/-- The positive twist `exp(a₁ b₂)` has a polar decomposition but its positive
part cannot be removed by any monoidal comparison. -/
theorem lattice_obstruction :
    let ω : associatorCocycles (Multiplicative (ℤ × ℤ)) ℂˣ := 1
    letI := matrixCStar ω
    letI := relabelMonoidal latticeTwist latticeTwist_cocycle
    Unitary.HasPolarFactorization (relabel (ω := ω) ω) ∧
      ∀ (F : VecG ℂ ω ⥤ VecG ℂ ω) [F.Monoidal] (i : relabel ω ≅ F), Unitary.IsUnitary F →
        ¬ NatTrans.IsMonoidal i.hom := by
  let := matrixCStar (1 : associatorCocycles (Multiplicative (ℤ × ℤ)) ℂˣ)
  let := relabelMonoidal latticeTwist latticeTwist_cocycle
  exact ⟨polar 1 (relabel 1), fun F _ i u => not_iso_isUnitaryMonoidalFunctor_latticeTwist F u i⟩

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
  refine ⟨VecG ℂ (1 : CatLib.associatorCocycles (Multiplicative (ℤ × ℤ)) ℂˣ), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, isCStarTensorCategory 1,
    isSemisimpleCStarCategory 1, isTensor, infinite_simpleClass ℂ _, relabel 1, inferInstance,
    IsFaithfulExactLinear.of_isEquivalence _, inferInstance, ?_⟩
  exact fun G _ η hG => lattice_obstruction.2 G η hG.2.2.2.1

end CatLib.TensorCategory
