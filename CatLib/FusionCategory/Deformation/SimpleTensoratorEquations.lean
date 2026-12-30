/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:14:57 +08:00
-/
module

public import CatLib.AlgebraicGeometry.EquationCoordinates
public import CatLib.CategoryTheory.Semisimple.MultivariableComponents
public import CatLib.FusionCategory.Deformation.BraidedTensoratorIdeal

/-! # Tensorator equations on simple pairs and triples

The two inverse equations and the crossing are evaluated on pairs of simple
representatives. Associativity is evaluated on triples. This restriction
preserves the full equation ideal.
Only the source needs to be semisimple.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Semisimple PolyMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
    (k : Type*) [Field k] [Linear k D] (F : C ⥤ D)

/-- The errors in the two inverse identities and associativity, restricted
to pairs and triples of simple objects. -/
abbrev TensoratorTests :=
  (∀ i j : SimpleClass C, F.obj i.rep ⊗ F.obj j.rep ⟶ F.obj i.rep ⊗ F.obj j.rep) ×
  (∀ i j : SimpleClass C, F.obj (i.rep ⊗ j.rep) ⟶ F.obj (i.rep ⊗ j.rep)) ×
  (∀ i j l : SimpleClass C, (F.obj i.rep ⊗ F.obj j.rep) ⊗ F.obj l.rep ⟶
    F.obj (i.rep ⊗ (j.rep ⊗ l.rep)))

/-- The same tests together with the crossing equation. -/
abbrev BraidedTests := TensoratorTests F ×
  (∀ i j : SimpleClass C, F.obj i.rep ⊗ F.obj j.rep ⟶ F.obj (j.rep ⊗ i.rep))

/-- The linear evaluation used to test monoidal structures. -/
def tensoratorTests :
    ((curriedTensorPre F ⟶ curriedTensorPre F) ×
     (curriedTensorPost F ⟶ curriedTensorPost F) × ThreeCochain F) →ₗ[k] TensoratorTests F :=
  (restrict₂ k (curriedTensorPre F) (curriedTensorPre F)).prodMap
    ((restrict₂ k (curriedTensorPost F) (curriedTensorPost F)).prodMap
      (restrict₃ k (curriedTensorPrePre F) (curriedTensorPostPost' F)))

/-- The linear evaluation used to test braided structures. -/
def braidedTests :=
  (tensoratorTests k F).prodMap (restrict₂ k (curriedTensorPre F) (curriedTensorPost F).flip)

variable (ss : ∀ X : C, IsFiniteSemisimple X) [F.Additive]

include ss in
theorem tensoratorTests_injective : Function.Injective (tensoratorTests k F) := by
  let (X : C) : ((curriedTensorPre F).obj X).Additive :=
    inferInstanceAs (F ⋙ tensorLeft (F.obj X)).Additive
  let (X : C) : ((curriedTensorPost F).obj X).Additive :=
    inferInstanceAs (tensorLeft X ⋙ F).Additive
  let : (curriedTensorPrePre F).Additive := ⟨by intros; ext; simp⟩
  let (X : C) : ((curriedTensorPrePre F).obj X).Additive := ⟨by intros; ext; simp⟩
  let (X Y : C) : (((curriedTensorPrePre F).obj X).obj Y).Additive :=
    inferInstanceAs (F ⋙ tensorLeft (F.obj X ⊗ F.obj Y)).Additive
  exact (restrict₂_injective k ss ss (curriedTensorPre F) (curriedTensorPre F)).prodMap
    ((restrict₂_injective k ss ss (curriedTensorPost F) (curriedTensorPost F)).prodMap
      (restrict₃_injective k ss ss ss (curriedTensorPrePre F) (curriedTensorPostPost' F)))

include ss in
theorem braidedTests_injective : Function.Injective (braidedTests k F) := by
  let (X : C) : ((curriedTensorPre F).obj X).Additive :=
    inferInstanceAs (F ⋙ tensorLeft (F.obj X)).Additive
  exact (tensoratorTests_injective k F ss).prodMap
    (restrict₂_injective k ss ss (curriedTensorPre F) (curriedTensorPost F).flip)

section
variable [Finite (SimpleClass C)] [∀ X Y : D, Module.Finite k (X ⟶ Y)]

omit [F.Additive] [MonoidalPreadditive C] [MonoidalPreadditive D] in
theorem finite_tensoratorTests : Module.Finite k (TensoratorTests F) := by
  unfold TensoratorTests
  infer_instance

omit [F.Additive] [MonoidalPreadditive C] [MonoidalPreadditive D] in
theorem finite_braidedTests : Module.Finite k (BraidedTests F) := by
  have := finite_tensoratorTests k F
  unfold BraidedTests
  infer_instance

end

variable [MonoidalLinear k D]
    [Module.Finite k (TwoCochain F)] [Module.Finite k (InverseTwoCochain F)]

include ss in
theorem tensoratorIdeal_eq_tests :
    monoidalTensoratorIdeal k F =
      Affine.equationIdeal ((tensoratorTests k F).isPolyMap.comp (tensoratorDefect_poly k F)) :=
  (Affine.EquationIdeal.of_injective _ _ (tensoratorTests_injective k F ss)).symm

variable [BraidedCategory C] [BraidedCategory D]

include ss in
theorem braidedIdeal_eq_tests :
    braidedTensoratorIdeal k F =
      Affine.equationIdeal ((braidedTests k F).isPolyMap.comp (braidedDefect_poly k F)) :=
  (Affine.EquationIdeal.of_injective _ _ (braidedTests_injective k F ss)).symm

end CatLib.DavydovYetter
