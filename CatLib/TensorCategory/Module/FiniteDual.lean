/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteFunctorCategory
public import CatLib.TensorCategory.Module.DoubleDualExact
public import CatLib.TensorCategory.Module.FunctorColimit
public import CatLib.TensorCategory.Module.DualLinear

/-! # Finiteness of the dual of an arbitrary finite module

The dual category is finite abelian, and composition is right exact
in both variables by evaluation. Exactness of the module in the sense
of projective actions is only needed later for rigidity.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000
universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]

local notation "D" => DualModuleCategory C M k

/-- The abelian structure on the dual is transported from right exact module functors. -/
@[instance_reducible] def abelian : Abelian D := by
  let := RightExactModuleFunctor.abelian k C M M
  let e := unmopEquiv (RightExactModuleFunctor C M M k)
  let : HasFiniteProducts D := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

attribute [local instance] abelian

theorem finiteAbelian : FiniteAbelianCategory k D := by
  let := RightExactModuleFunctor.abelian k C M M
  let := RightExactModuleFunctor.finiteAbelian k C M M
  let e := unmopEquiv (RightExactModuleFunctor C M M k)
  let : e.functor.Linear k := inferInstanceAs ((unmopFunctor _).Linear k)
  exact FiniteAbelianCategory.ofLinearEquivalence k e

omit [FiniteAbelianCategory k M] [LinearModuleCategory C M k] in
/-- Colimits of right exact module functors are computed objectwise. -/
theorem evaluation_rightExact (m : M) : PreservesFiniteColimits (actionRight D m) := by
  let (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
  let := RightExactModuleFunctor.evaluation_rightExact k (C := C) (N := M) m
  exact comp_preservesFiniteColimits (unmopEquiv (RightExactModuleFunctor C M M k)).functor
    (RightExactModuleFunctor.evaluation k C M m)

/-- Composition on the left preserves colimits since the outer functor is right exact. -/
theorem tensorLeft_rightExact (X : D) : PreservesFiniteColimits (tensorLeft X) := by
  have hc : ∀ {A B : D} (f : A ⟶ B), PreservesColimit (parallelPair f 0) (tensorLeft X) := by
    intro A B f
    apply preservesCokernels_of_evaluation
    intro m
    let := evaluation_rightExact (C := C) k m
    let : PreservesFiniteColimits X.unmop.obj.toFunctor := X.unmop.property.1
    exact comp_preservesFiniteColimits (actionRight D m) X.unmop.obj.toFunctor
  exact Functor.preservesFiniteColimits_of_preservesCokernels (tensorLeft X)

/-- Composition on the right preserves colimits by evaluating at the translated object. -/
theorem tensorRight_rightExact (X : D) : PreservesFiniteColimits (tensorRight X) := by
  have hc : ∀ {A B : D} (f : A ⟶ B), PreservesColimit (parallelPair f 0) (tensorRight X) := by
    intro A B f
    apply preservesCokernels_of_evaluation
    intro m
    exact evaluation_rightExact (C := C) k (X.unmop.obj.toFunctor.obj m)
  exact Functor.preservesFiniteColimits_of_preservesCokernels (tensorRight X)

end CatLib.DualModuleCategory
