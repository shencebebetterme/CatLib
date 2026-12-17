/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:47:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.CompositionExact
public import CatLib.TensorCategory.Module.FiniteFunctorCategory

/-! # The dual of a finite exact module category (EGNO §7.12)

The underlying functor category is finite abelian by §7.11.6.
Reversing the tensor order gives ordinary composition, with the
two module adjoints as duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
universe u v w

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]

local notation "D" => DualModuleCategory C M k

/-- The dual of a finite exact module category is finite multitensor over
the original field. The tensor unit need not be simple. -/
@[instance_reducible] def finiteMultitensorOfExact (exactM : IsExactModuleAction C M) :
    FiniteMultitensorCategory k D := by
  let := RightExactModuleFunctor.abelian k C M M
  let := RightExactModuleFunctor.finiteAbelian k C M M
  let e := unmopEquiv (RightExactModuleFunctor C M M k)
  let : HasFiniteProducts D := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let := abelianOfEquivalence e.functor
  let : e.functor.Linear k := inferInstanceAs ((unmopFunctor _).Linear k)
  let := FiniteAbelianCategory.ofLinearEquivalence k e
  let := RightExactModuleFunctor.dualRigid k exactM
  let : IsMultitensorCategory k D := {}
  exact FiniteMultitensorCategory.ofExisting k D

end CatLib.DualModuleCategory
