/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:15:40 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Adjoints
public import CatLib.TwoCategory.Semisimple
public import CatLib.TensorCategory.Module.CanonicalMultifusionFrobenius

/-! # Local semisimplicity of the bicategory of modules

Over an algebraically closed field of characteristic zero, two finite
semisimple module categories over a multifusion category have a finite
semisimple category of module functors. Present the source by a separable
algebra `A` and the target by `B`. A module functor then corresponds to
a left `A`-action in the semisimple category of right `B`-modules.

See EGNO §§7.10–7.11 on algebra presentations and Douglas–Reutter,
*Fusion 2-categories and a state-sum invariant for 4-manifolds*, §1.4.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
universe v u w t z
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type t}
    [Category.{v} C] [MultifusionCategory k C]

section
variable {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N]
    [FiniteAbelianCategory k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Module functors `M ⟶ N` split into finite sums of simples. The two
module categories may have different object universes, and neither
needs to be indecomposable. -/
theorem RightExactModuleFunctor.semisimple_of_multifusion
    (sM : ∀ x : M, IsFiniteSemisimple x) (sN : ∀ y : N, IsFiniteSemisimple y) :
    letI := RightExactModuleFunctor.abelian k C M N
    ∀ F : RightExactModuleFunctor C M N k, IsFiniteSemisimple F := by
  let := RightExactModuleFunctor.abelian k C M N
  obtain ⟨A, ⟨S⟩⟩ := ModuleInternalHom.exists_moduleEquivalence_of_finite (C := C) (M := M) k
  obtain ⟨B, ⟨T⟩⟩ := ModuleInternalHom.exists_moduleEquivalence_of_finite (C := C) (M := N) k
  let : S.toFunctor.Linear k := ModuleFunctor.linearOfAction k S.toModuleFunctor
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let : S.toFunctor.asEquivalence.symm.functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  let : T.toFunctor.asEquivalence.symm.functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  have sep := CanonicalAlgebra.separable_of_semisimple_modules k A
    (isFiniteSemisimple_of_equivalence S.toFunctor.asEquivalence.symm sM)
  have ss := isFiniteSemisimple_of_equivalence T.toFunctor.asEquivalence.symm sN
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  let : PreservesFiniteColimits (actionLeft (RightModules B.X) A.X) := (actionLeft_exact A.X).2
  let e := (ModuleFunctor.congrExact S T k).trans (RightExactModuleFunctor.evaluate k A B)
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact isFiniteSemisimple_of_equivalence e
    (LeftActionModules.semisimple (RightModules B.X) A.X k sep ss)

end

namespace TwoCategory.ModCat

/-- The bicategory of modules over a multifusion category has finite
semisimple hom categories `M ⟶ N` and bilinear whiskering. -/
instance locallyFiniteSemisimple : LocallyFiniteSemisimple k (ModCat.{v,u} k C) where
  toLocallyLinear := locallyLinear
  homSemisimple M N := Linear.IsFiniteSemisimple.of_finiteAbelian k (M ⟶ N)
    (RightExactModuleFunctor.semisimple_of_multifusion (C := C) k M.semisimple N.semisimple)

end TwoCategory.ModCat
end CatLib
