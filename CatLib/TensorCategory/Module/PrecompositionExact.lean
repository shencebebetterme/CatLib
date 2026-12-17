/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:54:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.PrecompositionAction

/-! # Exactness on objects of the Morita 2-functor (EGNO (7.36))

For finite exact module categories `M` and `N`, the source dual acts
on `Fun_C(M,N)` by precomposition. We verify finiteness, linearity
and the projective action criterion required for the target of (7.36).
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

/-- Reversing tensor order preserves finiteness and rigidity. -/
@[instance_reducible] def FiniteMultitensorCategory.reverseTensor (k : Type*) [Field k]
    (C : Type*) [Category* C] [FiniteMultitensorCategory k C] :
    FiniteMultitensorCategory k Cᴹᵒᵖ := by
  let e := unmopEquiv C
  let : e.functor.Linear k := inferInstanceAs ((unmopFunctor C).Linear k)
  let : HasFiniteProducts Cᴹᵒᵖ := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let := abelianOfEquivalence e.functor
  let := FiniteAbelianCategory.ofLinearEquivalence k e
  let : IsMultitensorCategory k Cᴹᵒᵖ := {}
  exact FiniteMultitensorCategory.ofExisting k Cᴹᵒᵖ

namespace RightExactModuleFunctor

instance precompose_additive {k : Type*} [Field k] {C M N : Type*} [Category* C]
    [MonoidalCategory C] [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    (T : Type*) [Category* T] [Abelian T] [Linear k T] [MonoidalLeftAction C T]
    [∀ X : C, (actionLeft T X).Additive] (F : RightExactModuleFunctor C M N k) :
    (precompose T F).Additive where
  map_add {_ _} _ _ := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    rfl

variable (k : Type*) [Field k] {C M N : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [EnoughProjectives C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]

/-- Postcomposition takes a projective functor to a projective functor,
since its right adjoint is again a left adjoint. -/
theorem postcompose_projective (exactM : IsExactModuleAction C M)
    (exactN : IsExactModuleAction C N) (F : RightExactModuleFunctor C M N k)
    {T : Type*} [Category* T] [Abelian T] [Linear k T] [MonoidalLeftAction C T]
    (G : RightExactModuleFunctor C T M k) (hG : Projective G) :
    Projective ((postcompose T F).obj G) := by
  let d := rightAdjointData F exactN
  let := (postcompose_hasAdjoints T d.1 exactN exactM).2
  exact (d.2.postcomposeAdjunction T).map_projective G hG

end RightExactModuleFunctor

namespace DualModuleCategory
open RightExactModuleFunctor

variable (k : Type*) [Field k] {C M N : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [EnoughProjectives C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]

/-- The projectivity condition in (7.36) follows by fixing a functor
and postcomposing the projective endofunctor with it. -/
theorem precompositionExact (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N) :
    IsExactModuleAction (DualModuleCategory C M k)ᴹᵒᵖ (RightExactModuleFunctor C M N k) := by
  intro F hF H
  exact postcompose_projective k exactM exactN H F.unmop.unmop
    (((mopMopEquivalence _).map_projective_iff F).mpr hF)

end DualModuleCategory

namespace DualModuleCategory

open RightExactModuleFunctor

universe u v w z
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]

local notation "E" => RightExactModuleFunctor C M M k
local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "R" => RightExactModuleFunctor C M N k

/-- The reverse dual, with the tensor order of (7.36). -/
@[instance_reducible] def reverseFiniteMultitensorOfExact (exactM : IsExactModuleAction C M) :
    FiniteMultitensorCategory k D := by
  let := finiteMultitensorOfExact k exactM
  exact FiniteMultitensorCategory.reverseTensor k _

/-- The action on the image category of (7.36) is linear, and exact
in the acting variable. -/
theorem precompositionLinearModuleCategory (exactM : IsExactModuleAction C M)
    (exactN : IsExactModuleAction C N) :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := RightExactModuleFunctor.abelian k C M N
    LinearModuleCategory D R k := by
  let := reverseFiniteMultitensorOfExact k exactM
  let := RightExactModuleFunctor.abelian k C M N
  let := RightExactModuleFunctor.finiteAbelian k C M N
  let : (mopMopEquivalence E).functor.Linear k := { map_smul _ _ := rfl }
  exact {
    additive_left F := inferInstanceAs (precompose N F.unmop.unmop).Additive
    linear_left F := inferInstanceAs ((precompose N F.unmop.unmop).Linear k)
    linear_right H := inferInstanceAs (((mopMopEquivalence E).functor ⋙ postcompose M H).Linear k)
    leftExact_right H := by
      let := (postcompose_exact M H exactM exactN).1
      exact inferInstanceAs (PreservesFiniteLimits ((mopMopEquivalence E).functor ⋙ postcompose M H))
    rightExact_right H := by
      let := (postcompose_exact M H exactM exactN).2
      exact inferInstanceAs (PreservesFiniteColimits ((mopMopEquivalence E).functor ⋙ postcompose M H)) }

/-- EGNO 7.12.16, object assignment. The image of every finite exact
module category is again finite and exact, even before imposing faithfulness
of the base module category needed for 2-equivalence. -/
theorem moritaImage (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N) :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := RightExactModuleFunctor.abelian k C M N
    FiniteAbelianCategory k R ∧ LinearModuleCategory D R k ∧ IsExactModuleAction D R :=
  ⟨RightExactModuleFunctor.finiteAbelian k C M N, precompositionLinearModuleCategory k exactM exactN,
    precompositionExact k exactM exactN⟩

end DualModuleCategory
end CatLib
