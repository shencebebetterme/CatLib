/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:00:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaOrbit

/-! # Faithfulness of the Morita image (EGNO 7.12.16)

For the action by precomposition of the reversed dual of `M`, an object
of `Fun_C(M,N)` with faithful underlying functor detects morphisms.
Such a functor exists if `N` is faithful over `C`. In particular this
applies to `Fun_C(M,C)`, without any faithfulness hypothesis on `M`.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

/-- The regular module category is faithful by evaluation at the unit. -/
theorem regular_isFaithfulModuleCategory (C : Type*) [Category* C] [MonoidalCategory C]
    [Abelian C] : IsFaithfulModuleCategory C C := by
  intro U _ _
  exact ⟨𝟙_ C, fun z => Simple.not_isZero U (z.of_iso (ρ_ U).symm)⟩

namespace DualModuleCategory

section
variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]

/-- The orbit at a faithful functor reflects equality of natural transformations. -/
theorem faithful_precomposition_orbit (F : RightExactModuleFunctor C M N k)
    [F.obj.toFunctor.Faithful] : (actionRight (DualModuleCategory C M k)ᴹᵒᵖ F).Faithful := by
  let := postcompose_faithful_of_faithful (A := F) M
  rw [actionRight_precomposition]
  infer_instance

end

universe u v w

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ

/-- The object assignment of (7.36) takes faithful module categories to faithful
ones. The target `N` need not itself be finite or exact. -/
theorem precompositionFaithful {N : Type*} [Category* N] [Abelian N] [Linear k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    (exactM : IsExactModuleAction C M) (hN : IsFaithfulModuleCategory C N) :
    letI := reverseFiniteMultitensorOfExact k exactM
    IsFaithfulModuleCategory D (RightExactModuleFunctor C M N k) := by
  let := reverseFiniteMultitensorOfExact k exactM
  obtain ⟨F, faithful⟩ := exists_faithful_module_functor k M hN
  let := faithful_precomposition_orbit F
  intro U _ _
  refine ⟨F, fun z => Simple.not_isZero U ((IsZero.iff_id_eq_zero U).mpr ?_)⟩
  exact (actionRight D F).map_injective (z.eq_of_src _ _)

/-- For the inverse Morita construction in (7.36), `Fun_C(M,C)` is faithful
over the reversed dual by precomposition. -/
theorem precompositionFaithfulRegular (exactM : IsExactModuleAction C M) :
    letI := reverseFiniteMultitensorOfExact k exactM
    IsFaithfulModuleCategory D (RightExactModuleFunctor C M C k) := by
  let := regularLinearModuleCategory (C := C) k
  exact precompositionFaithful k exactM (regular_isFaithfulModuleCategory C)

/-- All hypotheses on the module category used for the inverse construction
of (7.36), with the same abelian and monoidal structures throughout. -/
theorem regularMoritaImage (exactM : IsExactModuleAction C M) :
    letI := regularLinearModuleCategory (C := C) k
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := RightExactModuleFunctor.abelian k C M C
    let R := RightExactModuleFunctor C M C k
    FiniteAbelianCategory k R ∧ LinearModuleCategory D R k ∧
      IsExactModuleAction D R ∧ IsFaithfulModuleCategory D R := by
  let := regularLinearModuleCategory (C := C) k
  let := reverseFiniteMultitensorOfExact k exactM
  let := RightExactModuleFunctor.abelian k C M C
  have exactC : IsExactModuleAction C C := fun P _ X => projective_tensor_right P X
  obtain ⟨finite, linear, exact⟩ := moritaImage k exactM exactC
  exact ⟨finite, linear, exact, precompositionFaithfulRegular k exactM⟩

end DualModuleCategory
end CatLib
