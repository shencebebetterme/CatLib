/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:12:29 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.ComparisonEquivalence
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # The transported tensor category of weak representations

For EGNO 7.23.11 the underlying equivalence is the comparison equivalence
of 5.2.3. Mathlib transport supplies its coherence. In particular the unit
is the unit fiber, with the evaluation action of End F. The split tensor
product will be identified with the image of Δ(1) on ordinary tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k)
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, FiniteDimensional k (F.obj X)] [F.Faithful]

/-- The ordinary reconstruction equivalence before transport of tensor products. -/
def equivalence : C ≌ FiniteModuleRep k (End F) := by
  letI := comparison_isEquivalence k F
  exact (comparison k F).asEquivalence

/-- Use locally, to distinguish this structure from the one for an ordinary bialgebra. -/
@[instance_reducible] def monoidalCategory : MonoidalCategory (FiniteModuleRep k (End F)) :=
  Monoidal.transport (equivalence k F)

attribute [local instance] monoidalCategory

/-- The comparison functor is strong monoidal for the transported tensor product. -/
@[instance_reducible] def comparisonMonoidal : (comparison k F).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (equivalence k F)).functor.Monoidal

theorem unit_eq : 𝟙_ (FiniteModuleRep k (End F)) = (comparison k F).obj (𝟙_ C) := rfl

theorem tensor_eq (M N : FiniteModuleRep k (End F)) :
    M ⊗ N = (comparison k F).obj
      ((equivalence k F).inverse.obj M ⊗ (equivalence k F).inverse.obj N) := rfl

theorem tensorHom_eq {M M' N N' : FiniteModuleRep k (End F)} (f : M ⟶ M') (g : N ⟶ N') :
    f ⊗ₘ g = (comparison k F).map
      ((equivalence k F).inverse.map f ⊗ₘ (equivalence k F).inverse.map g) := rfl

end CatLib.FiberEnd.Weak
