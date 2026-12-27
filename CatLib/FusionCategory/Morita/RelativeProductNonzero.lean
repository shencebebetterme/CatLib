/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:42:30 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Outer
public import CatLib.TensorCategory.Module.NonzeroRelativeDeligne

/-! # Nonvanishing of the composite bimodule

Composing nonzero finite bimodules over an indecomposable middle
category yields a nonzero bimodule. The same applies to the
semisimple realization. See Kong–Zheng, *The center functor
is fully faithful*, §3, and quantum-topology R964 (4934c65).
-/

@[expose] public section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
universe u z
variable {k : Type*} [Field k]
    {C D E : Type z} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    (M : FiniteBimoduleCategory.{max u z,u} k C D)
    (N : FiniteBimoduleCategory.{max u z,u} k D E)

/-- Nonzero bimodules compose to a nonzero bimodule over an indecomposable base. -/
theorem relativeProduct_nonzero (hd : IsIndecomposableMultitensorCategory D)
    (m : M.carrier) (hm : ¬ IsZero m) (n : N.carrier) (hn : ¬ IsZero n) :
    ∃ p : (M.relativeProduct N).carrier, ¬ IsZero p :=
  (M.relativeTensor N).toRelativeDeligneTensorProduct.exists_nonzero hd m hm n hn

end CatLib.FiniteBimoduleCategory

namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MultifusionCategory.reverseTensor linearModule
set_option backward.isDefEq.respectTransparency false
universe u z
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type z} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    (M : FiniteSemisimpleBimoduleCategory.{max u z,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{max u z,u} k D E)

/-- Nonzero bimodules compose to a nonzero bimodule over an indecomposable base. -/
theorem relativeProduct_nonzero (hd : IsIndecomposableMultitensorCategory D)
    (m : M.carrier) (hm : ¬ IsZero m) (n : N.carrier) (hn : ¬ IsZero n) :
    ∃ p : (M.relativeProduct N).carrier, ¬ IsZero p :=
  M.toFinite.relativeProduct_nonzero N.toFinite hd m hm n hn

end CatLib.FiniteSemisimpleBimoduleCategory
