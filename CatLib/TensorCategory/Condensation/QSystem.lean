/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:25:20 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.StandardDuality
public import CatLib.TensorCategory.Module.SeparableAlgebra
public import CatLib.TensorCategory.Module.AlgebraTensor

/-! # Normalized Q-systems and dagger modules

We use the normalization `μ ∘ μ† = id_A` for a special dagger Frobenius algebra.
The algebra unit can have nonunit norm in this normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C] (A : C) [MonObj A]

/-- Daggering a monoid gives the comonoid `(A, Δ = μ†, ε = η†)`. -/
@[instance_reducible] def daggerComonObj : ComonObj A where
  counit := dagger η[A]
  comul := dagger μ[A]
  counit_comul := by
    simpa only [DaggerCategory.dagger_comp, UnitaryMonoidalCategory.dagger_whiskerRight,
      show dagger (λ_ A).hom = _ from UnitaryMonoidalCategory.leftUnitor_unitary A] using
      congrArg dagger (MonObj.one_mul A)
  comul_counit := by
    simpa only [DaggerCategory.dagger_comp, UnitaryMonoidalCategory.dagger_whiskerLeft,
      show dagger (ρ_ A).hom = _ from UnitaryMonoidalCategory.rightUnitor_unitary A] using
      congrArg dagger (MonObj.mul_one A)
  comul_assoc := by
    apply (cancel_mono (α_ A A A).inv).mp
    simpa only [DaggerCategory.dagger_comp, UnitaryMonoidalCategory.dagger_whiskerLeft,
      UnitaryMonoidalCategory.dagger_whiskerRight, show dagger (α_ A A A).hom = _ from
        UnitaryMonoidalCategory.associator_unitary A A A, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] using (congrArg dagger (MonObj.mul_assoc A)).symm

/-- A normalized Q-system has bimodule comultiplication `Δ = μ†` and `μ ∘ Δ = id_A`. -/
structure IsNormalizedQSystem : Prop where
  frobenius : IsBimoduleComultiplication (dagger μ[A])
  special : dagger μ[A] ≫ μ[A] = 𝟙 A

namespace IsNormalizedQSystem
variable {A} (h : IsNormalizedQSystem A)
include h

omit [UnitaryMonoidalCategory C] in
/-- The section `μ†` exhibits separability of the underlying algebra. -/
theorem separable : IsSeparableAlgebraObject A := ⟨_, h.frobenius, h.special⟩

/-- For `Δ = μ†`, the Frobenius equations hold for the actual dagger comonoid. -/
theorem isFrobenius : letI := daggerComonObj A; IsFrobeniusAlgebraObject A := h.frobenius

omit [UnitaryMonoidalCategory C] in
/-- A commutative normalized Q-system with `dim Hom(𝟙,A) = 1` is connected étale. -/
theorem connectedEtale (k : Type*) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
    [IsCommMonObj A] (connected : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    IsConnectedEtaleAlgebraObject k A := ⟨⟨inferInstance, h.separable⟩, connected⟩

/-- A dagger module has action adjoint `ρ†` equal to the canonical free-module section. -/
def daggerModule : ObjectProperty (RightModules A) := fun M =>
  dagger M.a = (rightModuleSeparation _ h.frobenius h.special).liftMap M

/-- All free modules `X ⊗ A` are dagger modules, with action adjoint `id_X ⊗ μ†`
followed by the inverse associator. -/
theorem daggerModule_free (X : C) : h.daggerModule ((rightModuleMonad A).free.obj X) := by
  unfold daggerModule
  rw [MonadSeparation.liftMap_free]
  change dagger ((α_ X A A).hom ≫ X ◁ μ[A]) = X ◁ dagger μ[A] ≫ (α_ X A A).inv
  simp [show dagger (α_ X A A).hom = _ from UnitaryMonoidalCategory.associator_unitary X A A]

/-- On dagger modules every intertwiner has a right-linear adjoint, `ρ_M ∘ (f† ⊗ A) = f† ∘ ρ_N`. -/
theorem dagger_linear {M N : RightModules A} (m : h.daggerModule M) (n : h.daggerModule N)
    (f : M ⟶ N) : dagger f.f ▷ A ≫ M.a = N.a ≫ dagger f.f := by
  have eq := (rightModuleSeparation _ h.frobenius h.special).liftMap_naturality M f
  rw [← m, ← n] at eq
  change f.f ≫ dagger N.a = dagger M.a ≫ f.f ▷ A at eq
  have adj := congrArg (fun z : M.A ⟶ N.A ⊗ A => dagger z) eq.symm
  erw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp,
    UnitaryMonoidalCategory.dagger_whiskerRight, DaggerCategory.dagger_dagger,
    DaggerCategory.dagger_dagger] at adj
  exact adj

/-- The full subcategory of compatible modules carries the ambient dagger on morphisms. -/
instance : DaggerCategory h.daggerModule.FullSubcategory where
  dagger {M N} f := ObjectProperty.homMk ⟨dagger f.hom.f, h.dagger_linear M.property N.property f.hom⟩
  dagger_id M := by apply ObjectProperty.hom_ext; apply Monad.Algebra.Hom.ext; exact DaggerCategory.dagger_id _
  dagger_comp f g := by apply ObjectProperty.hom_ext; apply Monad.Algebra.Hom.ext; exact DaggerCategory.dagger_comp _ _
  dagger_dagger f := by apply ObjectProperty.hom_ext; apply Monad.Algebra.Hom.ext; exact DaggerCategory.dagger_dagger _

end IsNormalizedQSystem
end CatLib
