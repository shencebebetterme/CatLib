/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:03:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.EssentialImageDescent
public import CatLib.TensorCategory.Module.MoritaCokernel
public import CatLib.TensorCategory.Module.MoritaFull
public import CatLib.TensorCategory.Module.MoritaComparison

/-! # Essential surjectivity on the Hom categories in EGNO 7.12.16

A faithful test functor `A : N → M` and its left adjoint present the
identity of `N` by functors factoring through `M`. For such factorizations
the equivariant comparison reduces to the lineator of the target object
`T`. Preservation of cokernels then gives the result for the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w z t
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]

attribute [local instance] RightExactModuleFunctor.abelian

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k
local notation "Y" => RightExactModuleFunctor C M P k

variable (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (exactP : IsExactModuleAction C P)

include exactM in
/-- Essential surjectivity on the Hom categories in (7.36). Fullness is
used only to descend a morphism in a cokernel presentation. -/
theorem moritaHom_essSurj (faithful : IsFaithfulModuleCategory C M) :
    (moritaHom k M exactN exactP).EssSurj where
  mem_essImage T := by
    obtain ⟨A, ha⟩ := exists_faithful_module_functor k N faithful
    let d := leftAdjointData A exactN
    let := (moritaHomFullyFaithful k M exactM exactN exactP faithful).full
    let K := moritaHom k M exactN exactP
    let G := moritaHom k M exactN exactN ⋙ postcompose X T
    let {U V : RightExactModuleFunctor C N P k} (f : U ⟶ V) :=
      moritaHom_preservesCokernel k M exactM exactN exactP f
    let {U V : RightExactModuleFunctor C N N k} (f : U ⟶ V) :=
      moritaComposite_preservesCokernel k M exactM exactN T f
    have h : K.essImage (G.obj (𝟙_ (RightExactModuleFunctor C N N k))) :=
      mem_essImage_of_covering_family K G (precompose N A).obj
        (fun I => ⟨(precompose N d.1).obj I, _, precompose_cover d.2 N I⟩)
        (fun B => ⟨_, ⟨moritaHomComparison k M exactN exactP A B T⟩⟩) _
    obtain ⟨F, ⟨e⟩⟩ := h
    exact ⟨F, ⟨e ≪≫ (postcompose X T).mapIso (moritaHomUnitIso k M exactN) ≪≫
      ObjectProperty.isoMk _ (ModuleFunctor.idComp T.obj)⟩⟩

end CatLib.DualModuleCategory
