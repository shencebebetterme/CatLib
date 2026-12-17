/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:01:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaHom
public import CatLib.TensorCategory.Module.FunctorCokernel

/-! # Cokernels for the Hom comparison in EGNO 7.12.16

At an object of the module functor category, the Hom comparison is
precomposition. The exactness results for composition therefore apply
pointwise. They also apply after postcomposing with a right-exact functor.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

/-- Cokernels are preserved by a functor to module functors when each
evaluation preserves finite colimits. -/
theorem RightExactModuleFunctor.preservesCokernels_of_evaluation
    {k : Type*} [Field k] {A R S : Type*} [Category* A] [MonoidalCategory A]
    [Category* R] [Abelian R] [Linear k R] [MonoidalLeftAction A R]
    [Category* S] [Abelian S] [Linear k S] [MonoidalLeftAction A S]
    [∀ a : A, (actionLeft S a).Additive]
    {E : Type*} [Category* E] [Abelian E]
    (G : E ⥤ RightExactModuleFunctor A R S k) [G.PreservesZeroMorphisms]
    (h : ∀ r : R, PreservesFiniteColimits (G ⋙ evaluation k A S r))
    {U V : E} (f : U ⟶ V) : PreservesColimit (parallelPair f 0) G := by
  let c := CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)
  have hc : IsColimit c := cokernelIsCokernel f
  refine preservesColimit_of_preserves_colimit_cocone hc ?_
  refine (c.isColimitMapCoconeEquiv G).symm ?_
  refine isColimitOfPointwise (c.map_condition G) ?_
  intro r
  let := h r
  exact c.mapIsColimit hc (G ⋙ evaluation k A S r)

namespace DualModuleCategory

section
variable (k : Type*) [Field k] {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [∀ c : C, (actionLeft N c).Additive]

instance precompositionAction_additive (A : (DualModuleCategory C M k)ᴹᵒᵖ) :
    (actionLeft (RightExactModuleFunctor C M N k) A).Additive :=
  inferInstanceAs (precompose N A.unmop.unmop).Additive

instance precompositionAction_linear [∀ c : C, (actionLeft N c).Linear k]
    (A : (DualModuleCategory C M k)ᴹᵒᵖ) :
    (actionLeft (RightExactModuleFunctor C M N k) A).Linear k :=
  inferInstanceAs ((precompose N A.unmop.unmop).Linear k)

end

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

instance moritaHom_additive : (moritaHom k M exactN exactP).Additive where
  map_add {_ _} _ _ := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext H
    rfl

instance moritaHom_linear : (moritaHom k M exactN exactP).Linear k where
  map_smul _ _ := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext H
    rfl

/-- Postcomposition by the identity gives the identity module functor. -/
def moritaHomUnitIso :
    (moritaHom k M exactN exactN).obj (𝟙_ (RightExactModuleFunctor C N N k)) ≅
      𝟙_ (RightExactModuleFunctor D X X k) := by
  let e : postcompose M (𝟙_ (RightExactModuleFunctor C N N k)) ≅ 𝟭 X :=
    NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (ModuleFunctor.compId H.obj)) (by
      intro H I f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change f.hom.hom.app m ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom.app m
      simp)
  let U := (moritaHom k M exactN exactN).obj (𝟙_ (RightExactModuleFunctor C N N k))
  let V := 𝟙_ (RightExactModuleFunctor D X X k)
  let e' : U.obj.toFunctor ≅ V.obj.toFunctor := e
  have equiv : IsModuleNatTrans D e'.hom := by
    intro A H
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := U.obj) (G := V.obj) e' equiv (equiv.inv e'))

include exactM in
/-- The functor on Hom categories in (7.36) preserves cokernels. -/
theorem moritaHom_preservesCokernel {U V : RightExactModuleFunctor C N P k} (f : U ⟶ V) :
    PreservesColimit (parallelPair f 0) (moritaHom k M exactN exactP) := by
  apply RightExactModuleFunctor.preservesCokernels_of_evaluation
  intro H
  exact (precompose_exact P H exactM exactN).2

include exactM in
/-- The presentation of the identity can be postcomposed with `T`. -/
theorem moritaComposite_preservesCokernel (T : RightExactModuleFunctor D X Y k)
    {U V : RightExactModuleFunctor C N N k} (f : U ⟶ V) :
    PreservesColimit (parallelPair f 0) (moritaHom k M exactN exactN ⋙ postcompose X T) := by
  apply RightExactModuleFunctor.preservesCokernels_of_evaluation
  intro H
  let := (precompose_exact N H exactM exactN).2
  let : PreservesFiniteColimits T.obj.toFunctor := T.property.1
  exact inferInstanceAs (PreservesFiniteColimits (precompose N H ⋙ T.obj.toFunctor))

end DualModuleCategory
end CatLib
