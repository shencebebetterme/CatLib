/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:43:01 +08:00
-/
module

public import CatLib.CategoryTheory.LinearAdjunction
public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.TensorCategory.Module.FiniteModules
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality

/-! # The regular module and its morphisms

The regular module `A_A` is free on `𝟙_ C`. In particular, evaluation on
the unit gives `Hom_A(A_A, M) ≃ₗ[k] Hom_C(𝟙_ C, M.A)`. See EGNO, §7.8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace RightModules
section
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The action `M.A ⊙ₗ regular A ⟶ M` is epi, since its underlying morphism
is split by the monad unit `M.A ⟶ M.A ⊗ A`. -/
instance actionMap_epi (M : RightModules A) : Epi (actionMap M) := by
  let : IsSplitEpi M.a := IsSplitEpi.mk' ⟨(rightModuleMonad A).η.app M.A, M.unit⟩
  exact @Monad.algebra_epi_of_epi _ _ (rightModuleMonad A) _ _ (actionMap M)
    (inferInstanceAs (Epi M.a))

/-- The free module on `𝟙_ C` is the regular module, via `𝟙_ C ⊗ A ≅ A`. -/
def freeUnitIsoRegular (A : C) [MonObj A] :
    (rightModuleMonad A).free.obj (𝟙_ C) ≅ regular A :=
  tensorModuleUnit A (regular A)
end

section
variable (k : Type*) [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (A : C) [MonObj A]

/-- Evaluation on the unit of `A` identifies `regular A ⟶ M` with `𝟙_ C ⟶ M.A`. -/
def regularHomLinearEquiv (M : RightModules A) : (regular A ⟶ M) ≃ₗ[k] (𝟙_ C ⟶ M.A) :=
  (Linear.homCongr k (freeUnitIsoRegular A).symm (Iso.refl M)).trans
    (LinearAdjunction.homEquiv k (rightModuleMonad A).adj _ _).symm

/-- Evaluation on the unit gives the forward map `f ↦ η[A] ≫ f.f`. -/
@[simp] theorem regularHomLinearEquiv_apply (M : RightModules A) (f : regular A ⟶ M) :
    regularHomLinearEquiv k A M f = η[A] ≫ f.f := by
  change ((rightModuleMonad A).adj.homEquiv (𝟙_ C) M)
    (((freeUnitIsoRegular A).hom ≫ f) ≫ 𝟙 M) = _
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Category.comp_id]
  change ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ η[A]) ≫ (λ_ A).hom ≫ f.f = η[A] ≫ f.f
  simp [unitors_equal]

/-- A map `g : 𝟙_ C ⟶ M.A` extends to a module map by the right action. -/
@[simp] theorem regularHomLinearEquiv_symm_apply (M : RightModules A) (g : 𝟙_ C ⟶ M.A) :
    ((regularHomLinearEquiv k A M).symm g).f = (λ_ A).inv ≫ g ▷ A ≫ M.a := by
  change ((freeUnitIsoRegular A).inv ≫
    (((rightModuleMonad A).adj.homEquiv (𝟙_ C) M).symm g) ≫ 𝟙 M).f = _
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Category.comp_id]
  rfl

/-- In particular, the regular endomorphism space satisfies
`(regular A ⟶ regular A) ≃ₗ[k] (𝟙_ C ⟶ A)`. -/
def regularEndLinearEquiv : (regular A ⟶ regular A) ≃ₗ[k] (𝟙_ C ⟶ A) :=
  regularHomLinearEquiv k A (regular A)
end

/-- The endomorphisms of a simple regular module are scalars. Via
evaluation on the unit this gives connectedness, without requiring a
semisimple category of modules. -/
theorem connected_of_simple_regular (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (A : C) [MonObj A]
    [HasKernels (RightModules A)] [FiniteDimensional k (𝟙_ C ⟶ A)] [Simple (regular A)] :
    Module.finrank k (𝟙_ C ⟶ A) = 1 := by
  let := (regularEndLinearEquiv k A).symm.finiteDimensional
  exact (regularEndLinearEquiv k A).finrank_eq.symm.trans
    (finrank_endomorphism_simple_eq_one k (regular A))

/-- A semisimple regular module is simple if `Module.finrank k (𝟙_ C ⟶ A) = 1`. -/
theorem simple_regular_of_finrank_one (k : Type*) [Field k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (A : C) [MonObj A] [PreservesFiniteColimits (tensorRight A)]
    (ss : IsFiniteSemisimple (regular A))
    (dim : Module.finrank k (𝟙_ C ⟶ A) = 1) : Simple (regular A) :=
  ss.simple_of_end_finrank_one k ((regularEndLinearEquiv k A).finrank_eq.trans dim)

end RightModules
end CatLib
