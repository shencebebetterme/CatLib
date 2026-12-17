/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:49:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualExactAction
public import CatLib.TensorCategory.Module.ExactDual
public import CatLib.TensorCategory.Module.FunctorCokernel

/-! # Linearity and exactness of evaluation on the dual category

The evaluation functor at a fixed object is exact by the regular-module
comparison and the exactness of precomposition. Thus the evaluation
action of EGNO 7.12.7 has all the linear module axioms of EGNO 7.3.1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace RightExactModuleFunctor

variable (k : Type*) [Field k] {C M : Type*} (N : Type*)
  [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]

variable [LinearModuleCategory C N k]
variable [LinearModuleCategory C M k] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [FiniteAbelianCategory k C]

/-- Evaluation at any object of a finite exact source preserves finite
limits and colimits, even if that object is not projective. -/
theorem evaluation_exact (exactM : IsExactModuleAction C M) (m : M) :
    PreservesFiniteLimits (evaluation k C N m) ∧ PreservesFiniteColimits (evaluation k C N m) := by
  let := regularLinearModuleCategory k (C := C)
  have exactC : IsExactModuleAction C C := fun P _ X => projective_tensor_right P X
  let L : RightExactModuleFunctor C C M k :=
    ⟨actionRightModuleFunctor m, LinearModuleCategory.rightExact_right (k := k) m,
      LinearModuleCategory.linear_right (k := k) m⟩
  obtain ⟨_, _⟩ := precompose_exact N L exactC exactM
  let e : precompose N L ⋙ (regularEquivalence k C N).functor ≅ evaluation k C N m :=
    NatIso.ofComponents (fun F => F.obj.toFunctor.mapIso (λₗ[C] m)) (by
      intro F G a
      exact (a.hom.hom.naturality (λₗ[C] m).hom).symm)
  exact ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩

end RightExactModuleFunctor

namespace DualModuleCategory

variable (k : Type*) [Field k] {C M : Type*}
  [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
  [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [FiniteAbelianCategory k C]

local notation "D" => DualModuleCategory C M k

/-- Evaluation in the acting variable is exact. -/
theorem actionRight_exact (exactM : IsExactModuleAction C M) (m : M) :
    PreservesFiniteLimits (actionRight D m) ∧ PreservesFiniteColimits (actionRight D m) := by
  obtain ⟨_, _⟩ := RightExactModuleFunctor.evaluation_exact k M exactM m
  let E := (unmopEquiv (RightExactModuleFunctor C M M k)).functor ⋙
    RightExactModuleFunctor.evaluation k C M m
  exact ⟨inferInstanceAs (PreservesFiniteLimits E), inferInstanceAs (PreservesFiniteColimits E)⟩

end DualModuleCategory

universe u v w

/-- With the finite multitensor structure on the dual, the given module
category is a linear module category under evaluation. -/
theorem DualModuleCategory.linearModuleCategory (k : Type*) [Field k]
    {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (exactM : IsExactModuleAction C M) :
    letI := finiteMultitensorOfExact k exactM
    LinearModuleCategory (DualModuleCategory C M k) M k := by
  let := finiteMultitensorOfExact k exactM
  exact {
    additive_left F := inferInstance
    linear_left F := inferInstance
    linear_right m := { map_smul _ _ := rfl }
    leftExact_right m := (actionRight_exact k exactM m).1
    rightExact_right m := (actionRight_exact k exactM m).2 }

end CatLib
