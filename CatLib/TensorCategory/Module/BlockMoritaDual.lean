/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:04:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaComposition
public import CatLib.TensorCategory.Module.MoritaEquivalence
public import CatLib.TensorCategory.Module.MoritaRestrictAlong
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence

/-! # Comparing the duals of two module categories

The witness is the category of module functors from `M` to `N`.
Precomposition gives the action of the reversed dual of `M`. Equivariant
endofunctors are given by postcomposition, by the local equivalence in
EGNO 7.12.16. Applied to two columns, this is the Morita step of 7.17.5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open DualModuleCategory
set_option backward.isDefEq.respectTransparency false

universe u v w z

/-- A change of tensor category on either side preserves a Morita witness
and its universes. On the acting side, restrict the action. On the other
side, precompose the comparison of module endofunctors. -/
theorem AreCategoricallyMoritaEquivalent.ofEquivalences
    {k : Type*} [Field k]
    {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [Abelian A] [Abelian B] [Abelian A'] [Abelian B']
    [Linear k A] [Linear k B] [Linear k A'] [Linear k B']
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
    (h : AreCategoricallyMoritaEquivalent.{u,v} k A B)
    (a : A' ≌ A) (b : B' ≌ B) [a.functor.Monoidal] [a.functor.Linear k]
    [b.functor.Monoidal] [b.functor.Linear k] :
    AreCategoricallyMoritaEquivalent.{u,v} k A' B' := by
  obtain ⟨M, _, _, _, _, _, ex, ⟨e⟩⟩ := h
  let : a.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := RestrictAction.action a.functor M
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    RestrictAction.linear (M := M) a.functor k, RestrictAction.exact a.functor ex,
    ⟨(e.ofTensorEquivalence b).restrictAlong a.functor⟩⟩

namespace BlockMorita
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (faithfulM : IsFaithfulModuleCategory C M)

local notation "A" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "B" => (DualModuleCategory C N k)ᴹᵒᵖ
local notation "R" => RightExactModuleFunctor C M N k
local notation "S" => RightExactModuleFunctor C N N k

/-- The postcomposition equivalence on endofunctors, with both tensor
orders converted to those of Definition 7.12.17. Only the source module
category must be faithful. -/
def dualEquivalence :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := reverseFiniteMultitensorOfExact k exactN
    letI := RightExactModuleFunctor.abelian k C M N
    MoritaDualEquivalence (C := A) (D := B) k R := by
  let := reverseFiniteMultitensorOfExact k exactM
  let := reverseFiniteMultitensorOfExact k exactN
  let := RightExactModuleFunctor.abelian k C M N
  let := precompositionLinearModuleCategory k exactM exactN
  let H := moritaHomEquivalence k M exactM exactN exactN faithfulM
  let : H.functor.Monoidal := moritaHom_monoidal k M exactN
  let : H.functor.Linear k := moritaHom_linear k M exactN exactN
  let : (mopMopEquivalence S).functor.Linear k := { map_smul _ _ := rfl }
  let e := (mopMopEquivalence S).trans H
  let : e.functor.Monoidal :=
    inferInstanceAs ((mopMopEquivalence S).functor ⋙ H.functor).Monoidal
  let : e.functor.Linear k :=
    inferInstanceAs (((mopMopEquivalence S).functor ⋙ H.functor).Linear k)
  exact MoritaDualEquivalence.ofEndEquivalence k e

include faithfulM in
/-- The reversed duals of two finite exact module categories are Morita
equivalent if the first module category is faithful. -/
theorem areCategoricallyMoritaEquivalent :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := reverseFiniteMultitensorOfExact k exactN
    AreCategoricallyMoritaEquivalent.{max u v w z, max v w} k A B := by
  let := reverseFiniteMultitensorOfExact k exactM
  let := reverseFiniteMultitensorOfExact k exactN
  let := RightExactModuleFunctor.abelian k C M N
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
    precompositionLinearModuleCategory k exactM exactN, precompositionExact k exactM exactN,
    ⟨dualEquivalence k exactM exactN faithfulM⟩⟩

include exactM exactN faithfulM in
/-- A tensor realization of each reversed dual, for example as its
diagonal block, transports the comparison to those two categories. -/
theorem ofEquivalences {A' B' : Type*} [Category* A'] [Category* B']
    [Abelian A'] [Abelian B'] [Linear k A'] [Linear k B']
    [MonoidalCategory A'] [MonoidalCategory B']
    (a : A' ≌ A) (b : B' ≌ B) [a.functor.Monoidal] [a.functor.Linear k]
    [b.functor.Monoidal] [b.functor.Linear k] :
    AreCategoricallyMoritaEquivalent.{max u v w z, max v w} k A' B' := by
  let := reverseFiniteMultitensorOfExact k exactM
  let := reverseFiniteMultitensorOfExact k exactN
  exact (areCategoricallyMoritaEquivalent k exactM exactN faithfulM).ofEquivalences a b

end BlockMorita
end CatLib
