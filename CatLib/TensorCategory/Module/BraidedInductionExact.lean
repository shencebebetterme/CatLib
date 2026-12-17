/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:05:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.BraidedInduction
public import CatLib.TensorCategory.Module.ExactPairTensor
public import CatLib.TensorCategory.Module.FaithfulAction

/-! # Exactness and faithfulness of braided induction

Evaluation on the module category gives the original action in the acting
variable. Evaluation at a separator reflects short exact sequences, so it
suffices to check exactness there. Faithfulness comes from any module
object on which the action of the acting category is faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    [BraidedCategory C] {M : Type w} [Category.{v} M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
local instance braidedInductionPreservesColimits (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance braidedInductionActionAdditive (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
local notation "𝒟" => DualModuleCategory C M k
local notation "P" => positiveInduction k C M
local notation "N" => negativeInduction k C M

instance positive_additive : (P).Additive where
  map_add {X Y f g} := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_add (f := f) (g := g)

instance negative_additive : (N).Additive where
  map_add {X Y f g} := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_add (f := f.unmop) (g := g.unmop)

instance positive_linear : (P).Linear k where
  map_smul {X Y} f r := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_smul r f

instance negative_linear : (N).Linear k where
  map_smul {X Y} f r := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_smul r f.unmop

theorem positive_isTensorFunctor (ex : IsExactModuleAction C M) (hf : IsFaithfulModuleCategory C M) :
    let := finiteMultitensorOfExact k ex
    IsTensorFunctor k (P) := by
  let := finiteMultitensorOfExact k ex
  obtain ⟨m,hm⟩ := hf.exists_faithful_actionRight k
  let := hm
  let : (P).Faithful := ⟨fun h => (actionRight C m).map_injective
    (congrArg ((actionRight 𝒟 m).map) h)⟩
  obtain ⟨X, _, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let := faithful_eval_of_separator (D := C) k M X sep
  obtain ⟨_,_⟩ := actionRight_exact k ex X
  refine { exactSeq := fun S hS => ?_ }
  apply ShortExact.reflects_shortExact_of_faithful (actionRight 𝒟 X)
  exact hS.map_of_exact (actionRight C X)

local instance braidedInductionReverseAbelian {A : Type*} [Category* A] [Abelian A] : Abelian Aᴹᵒᵖ := by
  let e := unmopEquiv A
  let : HasFiniteProducts Aᴹᵒᵖ := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

theorem negative_isTensorFunctor (ex : IsExactModuleAction C M) (hf : IsFaithfulModuleCategory C M) :
    let := finiteMultitensorOfExact k ex
    IsTensorFunctor k (N) := by
  let := finiteMultitensorOfExact k ex
  obtain ⟨m,hm⟩ := hf.exists_faithful_actionRight k
  let := hm
  let : (N).Faithful := ⟨fun h => Quiver.Hom.unmop_inj ((actionRight C m).map_injective
    (congrArg ((actionRight 𝒟 m).map) h))⟩
  obtain ⟨X, _, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let := faithful_eval_of_separator (D := C) k M X sep
  obtain ⟨_,_⟩ := actionRight_exact k ex X
  refine { exactSeq := fun S hS => ?_ }
  apply ShortExact.reflects_shortExact_of_faithful (actionRight 𝒟 X)
  let : (unmopFunctor C).IsEquivalence := inferInstanceAs (unmopEquiv C).functor.IsEquivalence
  exact hS.map_of_exact (unmopFunctor C ⋙ actionRight C X)

end CatLib.DualModuleCategory
