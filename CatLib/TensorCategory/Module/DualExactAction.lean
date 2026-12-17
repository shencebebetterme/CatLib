/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:48:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.CompositionExact
public import CatLib.TensorCategory.Module.DoubleDualAction
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints

/-! # Exactness of the action of the dual category (EGNO 7.12.7)

Precomposing with the orbit functor `X ↦ X ⊙ m` turns evaluation at `m`
into evaluation at the tensor unit. The latter is an equivalence on
module functors out of the regular module. The former preserves projectives
because its right adjoint is itself a left adjoint by EGNO 7.11.3.

This argument applies to projective functors from a finite exact module
category to any linear module category. It needs neither a chosen algebra
presentation of the module category nor indecomposability.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M N : Type*}
  [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
  [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]

namespace RightExactModuleFunctor

variable (C N) in
/-- Restricting the regular module equivalence to right-exact linear
functors still gives an equivalence. Each object `n` has the preimage
`X ↦ X ⊙ n`, which is linear and exact by the module axioms. -/
def regularEquivalence : RightExactModuleFunctor C C N k ≌ N := by
  let U := (rightExactModuleFunctor C C N k).ι
  let : U.EssSurj := ⟨fun F =>
    ⟨⟨actionRightModuleFunctor (F.toFunctor.obj (𝟙_ C)),
        LinearModuleCategory.rightExact_right (k := k) (F.toFunctor.obj (𝟙_ C)),
        LinearModuleCategory.linear_right (k := k) (F.toFunctor.obj (𝟙_ C))⟩,
      ⟨ModuleFunctor.regularComparison F⟩⟩⟩
  let : U.IsEquivalence := {}
  exact U.asEquivalence.trans (ModuleFunctor.regularEquivalence C N)

variable [RigidCategory C] [EnoughProjectives C]

/-- Precomposition preserves projectives when the source and target of
the fixed module functor are finite exact module categories. -/
theorem precompose_projective [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (F : RightExactModuleFunctor C M N k) {T : Type*} [Category* T] [Abelian T]
    [Linear k T] [MonoidalLeftAction C T] (G : RightExactModuleFunctor C N T k)
    (hG : Projective G) : Projective ((precompose T F).obj G) := by
  let d := leftAdjointData F exactM
  let := (precompose_hasAdjoints T d.1 exactN exactM).2
  exact (d.2.precomposeAdjunction T).map_projective G hG

end RightExactModuleFunctor

variable [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The regular action is linear and exact in each argument by rigidity. -/
theorem regularLinearModuleCategory [LocallyFinite k C] :
    LinearModuleCategory C C k where
  additive_left X := inferInstanceAs (tensorLeft X).Additive
  linear_left X := inferInstanceAs ((tensorLeft X).Linear k)
  linear_right X := inferInstanceAs ((tensorRight X).Linear k)
  leftExact_right X := by
    let := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
    exact inferInstanceAs (PreservesFiniteLimits (tensorRight X))
  rightExact_right X := inferInstanceAs (PreservesFiniteColimits (tensorRight X))

variable [FiniteAbelianCategory k C] [FiniteAbelianCategory k M]

/-- A projective module functor from an exact module category has
projective values, including on objects that need not be projective. -/
theorem RightExactModuleFunctor.projective_obj (exactM : IsExactModuleAction C M)
    (F : RightExactModuleFunctor C M N k) (hF : Projective F) (m : M) :
    Projective (F.obj.toFunctor.obj m) := by
  let := regularLinearModuleCategory k (C := C)
  have exactC : IsExactModuleAction C C := fun P _ X => projective_tensor_right P X
  let L : RightExactModuleFunctor C C M k :=
    ⟨actionRightModuleFunctor m, LinearModuleCategory.rightExact_right (k := k) m,
      LinearModuleCategory.linear_right (k := k) m⟩
  have h := precompose_projective k exactC exactM L F hF
  have h' := ((regularEquivalence k C N).map_projective_iff _).mpr h
  exact Projective.of_iso (F.obj.toFunctor.mapIso (λₗ[C] m)) h'

/-- EGNO 7.12.7. The dual acts exactly by evaluation, with composition
as its monoidal product in the book's order. -/
theorem DualModuleCategory.isExactModuleAction (exactM : IsExactModuleAction C M) :
    IsExactModuleAction (DualModuleCategory C M k) M := by
  intro F hF m
  exact RightExactModuleFunctor.projective_obj k exactM F.unmop
    (((unmopEquiv _).map_projective_iff F).mpr hF) m

end CatLib
