/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:30:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationFaithfulness
public import CatLib.TensorCategory.Module.MoritaWitness
public import CatLib.TensorCategory.Module.ExactPairTensor
public import CatLib.TensorCategory.Module.BlockMoritaDualTensor
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # The tensor functor of right translations for an inverse pair -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] FiniteTensorCategory.reverseTensor monoidalOppositeLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option maxHeartbeats 1400000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C D M N : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction C N]
    [LinearModuleCategory C M k] [LinearModuleCategory Dᴹᵒᵖ M k]
    [LinearModuleCategory D N k] [LinearModuleCategory Cᴹᵒᵖ N k]
    [b : BimoduleCategory C D M] [d : BimoduleCategory D C N]
    (p : InverseBimoduleCategories.{v,u} k C D M N)

namespace BimoduleCategory
variable (k b)

omit [LinearModuleCategory C M k] in
theorem translation_rex (Y : D) :
    rightExactLinear k M M (b.rightTranslations.obj Y).toFunctor :=
  ⟨(actionLeft_exact (M := M) (mop Y)).2,LinearModuleCategory.linear_left (k := k) (mop Y)⟩

def rightExactTranslations : D ⥤ RightExactModuleFunctor C M M k :=
  (rightExactModuleFunctor C M M k).lift b.rightTranslations (b.translation_rex k)

instance : (b.rightExactTranslations k).Monoidal :=
  monoidalLift (rightExactModuleFunctor C M M k) b.rightTranslations (b.translation_rex k)

/-- Right translation with the tensor order used in Remark 2.11. -/
def dualTranslations : Dᴹᵒᵖ ⥤ DualModuleCategory C M k :=
  reversedFunctor (b.rightExactTranslations k)

local notation "L" => b.dualTranslations k
instance : (L).Monoidal := inferInstanceAs (reversedFunctor (b.rightExactTranslations k)).Monoidal

instance : (L).Additive where
  map_add {X Y f g} := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let F := actionRight Dᴹᵒᵖ m
    let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _
      (LinearModuleCategory.rightExact_right (C := Dᴹᵒᵖ) (k := k) m)
    exact F.map_add (f := f) (g := g)

instance : (L).Linear k where
  map_smul {X Y} f r := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight Dᴹᵒᵖ m).map_smul r f

def fullyFaithful_dualTranslations (ff : b.rightTranslations.FullyFaithful) :
    (L).FullyFaithful where
  preimage a := (ff.preimage a.unmop.hom).mop
  map_preimage _ := Quiver.Hom.unmop_inj (ObjectProperty.hom_ext _ (ff.map_preimage _))
  preimage_map f := Quiver.Hom.unmop_inj (ff.preimage_map f.unmop)

end BimoduleCategory

namespace InverseBimoduleCategories
local notation "L" => b.dualTranslations k

include p
def fullyFaithful_dualTranslations : (L).FullyFaithful := by
  obtain ⟨_,_⟩ := p.translations_fully_faithful
  exact b.fullyFaithful_dualTranslations k (Functor.FullyFaithful.ofFullyFaithful _)

omit [LinearModuleCategory D N k] [LinearModuleCategory Cᴹᵒᵖ N k] in
theorem tensor_dualTranslations [FiniteAbelianCategory k M] (ex : IsExactModuleAction C M) :
    letI := finiteMultitensorOfExact k ex
    IsTensorFunctor k (L) := by
  let := finiteMultitensorOfExact k ex
  let := p.fullyFaithful_dualTranslations.faithful
  obtain ⟨X, _, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let := faithful_eval_of_separator (D := C) k M X sep
  obtain ⟨_,_⟩ := actionRight_exact k ex X
  let : (actionRight (DualModuleCategory C M k) X).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (actionRight_exact k ex X).2
  let : (actionRight Dᴹᵒᵖ X).Additive := rightExactFunctor_le_additiveFunctor _ _ _
    (LinearModuleCategory.rightExact_right (C := Dᴹᵒᵖ) (k := k) X)
  let : (actionRight (DualModuleCategory C M k) X).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  let : (actionRight Dᴹᵒᵖ X).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  refine { exactSeq := fun S hS => ?_ }
  apply ShortExact.reflects_shortExact_of_faithful (actionRight (DualModuleCategory C M k) X)
  exact hS.map_of_exact (actionRight Dᴹᵒᵖ X)

end InverseBimoduleCategories
end CatLib
