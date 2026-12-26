/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The algebras of a right exact linear monad on a finite linear abelian category form a finite
linear abelian category.
-/
public import CatLib.CategoryTheory.Abelian.Morita
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Preadditive.EilenbergMoore
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Logic.Small.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section
/-! # Algebras of a right exact linear monad -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace MonadAlgebra

section Linear

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  (T : Monad M) [Functor.Additive (T : M ⥤ M)] [Functor.Linear k (T : M ⥤ M)]

/-- The category of algebras of a `k`-linear monad on a `k`-linear category is `k`-linear:
a scalar multiple of a morphism of algebras is a morphism of algebras. -/
@[reducible]
def linear : Linear k T.Algebra where
  homModule X Y :=
    { smul := fun c f =>
        { f := c • f.f
          h := by rw [Functor.map_smul, Linear.smul_comp, f.h, Linear.comp_smul] }
      one_smul := fun f => Monad.Algebra.Hom.ext (one_smul k f.f)
      mul_smul := fun c c' f => Monad.Algebra.Hom.ext (mul_smul c c' f.f)
      smul_zero := fun c => Monad.Algebra.Hom.ext (smul_zero c)
      smul_add := fun c f g => Monad.Algebra.Hom.ext (smul_add c f.f g.f)
      add_smul := fun c c' f => Monad.Algebra.Hom.ext (add_smul c c' f.f)
      zero_smul := fun f => Monad.Algebra.Hom.ext (zero_smul k f.f) }
  smul_comp _ _ _ c f g := Monad.Algebra.Hom.ext (Linear.smul_comp _ _ _ c f.f g.f)
  comp_smul _ _ _ f c g := Monad.Algebra.Hom.ext (Linear.comp_smul _ _ _ f.f c g.f)

attribute [local instance] linear

/-- The forgetful functor from the algebras of a linear monad is linear. -/
theorem forget_linear : T.forget.Linear k :=
  ⟨fun _ _ => rfl⟩

/-- The morphisms between two algebras form a finite-dimensional space when the morphisms
between the underlying objects do. -/
theorem finite_hom (X Y : T.Algebra) [Module.Finite k (X.A ⟶ Y.A)] :
    Module.Finite k (X ⟶ Y) := by
  let φ : (X ⟶ Y) →ₗ[k] (X.A ⟶ Y.A) :=
    { toFun := fun f => f.f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective φ fun f g h => Monad.Algebra.Hom.ext h

end Linear

end MonadAlgebra

end CatLib.TensorCategory
