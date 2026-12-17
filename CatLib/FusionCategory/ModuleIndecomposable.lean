/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:33:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.SimpleSupport
public import CatLib.TensorCategory.Module.RegularModuleHom
public import CatLib.TensorCategory.Module.RightModuleActionLinear

/-! # Simple generators and indecomposable module categories

Every right module `M` is a quotient of `M.A ⊙ₗ regular A`. When the regular
module `A_A` is simple and `C_A` is semisimple, rigidity therefore makes
the action of `C` on `C_A` indecomposable. The identity
`End_A(A_A) ≃ₗ[k] Hom_C(𝟙, A)` gives a criterion in terms of the algebra.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §§7.3 and 7.8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace RightModules

/-- For semisimple `C_A`, simplicity of `A_A` implies that the left action
`(X ⊙ₗ M).A = X ⊗ M.A` on right modules is indecomposable. -/
theorem indecomposable_of_simple_regular {C : Type*} [Category* C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C]
    (A : C) [MonObj A]
    (ss : ∀ M : RightModules A, IsFiniteSemisimple M) (reg : Simple (regular A)) :
    IsIndecomposableSemisimpleAction (C := C) (M := RightModules A) :=
  .of_simple_generator ss (regular A) fun j => ⟨j.rep.A, actionMap j.rep, inferInstance⟩

/-- For a separable algebra with `Module.finrank k (𝟙_ C ⟶ A) = 1` in a fusion category,
`C_A` is indecomposable as a `C`-module category. -/
theorem indecomposable_of_separable_of_finrank_one (k : Type*) [Field k]
    {C : Type*} [Category* C] [FusionCategory k C] (A : C) [MonObj A]
    (sep : IsSeparableAlgebraObject A) (dim : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    IsIndecomposableSemisimpleAction (C := C) (M := RightModules A) :=
  indecomposable_of_simple_regular A (semisimple_of_fusion k sep)
    (simple_regular_of_finrank_one k A (semisimple_of_fusion k sep _) dim)

end RightModules
end CatLib
