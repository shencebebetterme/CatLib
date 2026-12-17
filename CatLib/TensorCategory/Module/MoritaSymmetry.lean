/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:16:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaWitness
public import CatLib.TensorCategory.Module.MoritaRestrictAlong
public import CatLib.TensorCategory.Module.MoritaSecondDual
public import CatLib.TensorCategory.Module.PrecompositionFaithful

/-! # Symmetry of categorical Morita equivalence (EGNO 7.12.18)

For a witness `M` to the comparison of `C` and `D`, the reverse witness
is `Q = Fun_C(M,C)`. Its action is precomposition, restricted along the
given tensor equivalence from `D` to the reversed dual. The tensor
equivalence with the second dual supplies the reverse comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open DualModuleCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian

universe u v w
variable {k : Type*} [Field k]

section
variable {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

local notation "B" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k

/-- A finite faithful exact witness gives the reverse Morita comparison even
for multitensor categories, with no algebraic closure assumption. -/
theorem MoritaDualEquivalence.symmOfFaithful
    (e : MoritaDualEquivalence (C := C) (D := D) k M)
    (h : IsExactModuleAction C M) (faithful : IsFaithfulModuleCategory C M) :
    AreCategoricallyMoritaEquivalent.{max u v w, max v w} k D C := by
  let := reverseFiniteMultitensorOfExact k h
  let : RigidCategory B := (reverseFiniteMultitensorOfExact k h).rigid
  obtain ⟨finQ, linQ, exactQ, _⟩ := regularMoritaImage k h
  let := moritaSecondDual_isEquivalence k C M h faithful
  let a := (moritaSecondDual k C M).asEquivalence
  let : a.functor.Monoidal := moritaSecondDual_monoidal k C M
  let : a.functor.Linear k := moritaSecondDual_linear k C M
  let t := MoritaDualEquivalence.ofReverse k a
  let r := e.reverseEquivalence.functor
  let := RestrictAction.action r Q
  exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance,
    RestrictAction.linear (M := Q) r k, RestrictAction.exact r exactQ,
    ⟨t.restrictAlong r⟩⟩

end

/-- EGNO 7.12.18, symmetry. An arbitrary witness is automatically finite
and faithful. The reverse witness has the universes of `Fun_C(M,C)`. -/
theorem AreCategoricallyMoritaEquivalent.symm_of_finiteTensor
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {D : Type*} [Category* D] [TensorCategory k D]
    (h : AreCategoricallyMoritaEquivalent.{w,v} k C D) :
    AreCategoricallyMoritaEquivalent.{max u v w, max v w} k D C := by
  obtain ⟨M, _, _, _, _, _, _, exactM, faithful, ⟨e⟩⟩ := h.exists_finite_faithful
  exact e.symmOfFaithful exactM faithful

end CatLib
