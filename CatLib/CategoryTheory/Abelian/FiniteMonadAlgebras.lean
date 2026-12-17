/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:34:27 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MonadAlgebras
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Abelian.FiniteLength

/-! # Finite abelian categories of algebras for a linear monad

For a right-exact linear monad on a finite abelian category, the free
algebra on a projective generator is again a projective generator.
See EGNO, *Tensor Categories*, §1.8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

namespace MonadAlgebras
variable {C : Type*} [Category* C] [Preadditive C] (T : Monad C) [(T : C ⥤ C).Additive]
  (k : Type*) [Semiring k] [Linear k C] [(T : C ⥤ C).Linear k]

/-- Scalar multiplication on intertwiners is pointwise, `U(r • f) = r • U(f)`. -/
@[instance_reducible] def homModule (X Y : T.Algebra) : Module k (X ⟶ Y) := by
  letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.f, by
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, f.h]⟩⟩
  exact Function.Injective.module k (T.forget.mapAddHom (X := X) (Y := Y))
    T.forget.map_injective fun _ _ => rfl

instance : Linear k T.Algebra where
  homModule := homModule T k
  smul_comp _ _ _ r f g := Monad.Algebra.Hom.ext (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Monad.Algebra.Hom.ext (Linear.comp_smul _ _ _ f.f r g.f)

instance : T.forget.Linear k where map_smul _ _ := rfl
instance : T.free.Additive where map_add := by intros; apply Monad.Algebra.Hom.ext; apply Functor.map_add
instance : T.free.Linear k where map_smul f r := Monad.Algebra.Hom.ext ((T : C ⥤ C).map_smul r f)

end MonadAlgebras

namespace MonadAlgebras
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
  [FiniteAbelianCategory k M] (T : Monad M) [(T : M ⥤ M).Additive] [(T : M ⥤ M).Linear k]
  [PreservesFiniteColimits (T : M ⥤ M)]

/-- A right-exact linear monad on a finite abelian category has Hom-finite,
finite-length algebras. Both assertions are detected on carrier objects. -/
theorem locallyFinite : LocallyFinite k T.Algebra where
  hom_finite _ _ := FiniteDimensional.of_injective (T.forget.mapLinearMap k) T.forget.map_injective
  finite_length := HasFiniteLength.of_faithful_exact k T.forget

/-- For a right-exact linear monad on a finite abelian category, the category
of algebras is finite abelian. If G generates the base, the free algebra
T(G) generates the algebra category. -/
theorem finiteAbelian : FiniteAbelianCategory k T.Algebra := by
  let := locallyFinite k T
  obtain ⟨G,proj,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let := T.adj.map_projective G proj
  exact FiniteAbelianCategory.ofProjectiveSeparator k (T.free.obj G) (sep.leftAdjoint_obj T.adj)

end MonadAlgebras
end CatLib
