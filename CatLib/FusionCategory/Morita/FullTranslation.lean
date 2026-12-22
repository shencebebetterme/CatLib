/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:18:54 +08:00
-/
module

public import CatLib.TensorCategory.Center.TranslationDimension
public import CatLib.TwoCategory.Modules.Relative.Translations

/-! # Detecting self-duality by full faithfulness of translation -/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits DualModuleCategory FiniteTensorCategory
attribute [local instance] FiniteTensorCategory.reverseTensor MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe u v

variable (k : Type*) [Field k] [IsAlgClosed k] {D M : Type u}
    [Category.{v} D] [Category.{v} M] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [Nonempty (SimpleClass M)]
    [MonoidalLeftAction D M] [MonoidalRightAction D M]
    [LinearModuleCategory D M k] [LinearModuleCategory Dᴹᵒᵖ M k]
    (b : BimoduleCategory D D M)

/-- A fully faithful action of a semisimple tensor category on an
indecomposable exact module over itself realizes the entire dual. -/
theorem self_dual [∀ X : Dᴹᵒᵖ, Projective X] (ex : IsExactModuleAction D M)
    (irr : IsIndecomposableModuleCategory k D M) (ff : b.rightTranslations.FullyFaithful) :
    (b.dualTranslations k).IsEquivalence := by
  let F := b.dualTranslations k
  let := finiteTensorOfIndecomposable k ex irr
  let ff' := b.fullyFaithful_dualTranslations k ff
  let := ff'.full
  let := ff'.faithful
  obtain ⟨_,_⟩ := exact_of_all_projective F
  let : IsTensorFunctor k F := { exactSeq := fun _ h => h.map_of_exact F }
  have d := IsTensorFunctor.injectiveDimension k F
  rw [globalFPDim_reverse,← globalFPDim_of_exact k ex irr] at d
  exact d.2.mp rfl

end CatLib.BimoduleCategory

namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] FusionCategory.reverseTensor monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {D : Type u} [Category.{v} D] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{u,v} k D D)

theorem linearRight : LinearModuleCategory Dᴹᵒᵖ M.carrier k := by
  let (X : Dᴹᵒᵖ) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k:=k)) X
  let (m : M.carrier) : (actionRight Dᴹᵒᵖ m).Additive := {
    map_add := fun {_ _ f g} => by
      let : (MonoidalRightAction.actionLeft D m).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.rightAt m).1
      exact (MonoidalRightAction.actionLeft D m).map_add (f := f.unmop) (g := g.unmop) }
  exact {
    additive_left X := rightExactFunctor_le_additiveFunctor _ _ _ (M.rightBy X.unmop).1
    linear_left X := (M.rightBy X.unmop).2
    linear_right m := ⟨fun f r => (M.rightAt m).2.map_smul f.unmop r⟩
    leftExact_right m := (exact_of_all_projective _).1
    rightExact_right m := (exact_of_all_projective _).2 }

theorem linearDouble : LinearModuleCategory Dᴹᵒᵖᴹᵒᵖ M.carrier k := by
  let (X : Dᴹᵒᵖᴹᵒᵖ) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k:=k)) X
  let (m : M.carrier) : (actionRight Dᴹᵒᵖᴹᵒᵖ m).Additive := {
    map_add := fun {_ _ f g} => by
      let : (actionRight D m).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.leftAt m).1
      exact (actionRight D m).map_add (f := f.unmop.unmop) (g := g.unmop.unmop) }
  exact {
    additive_left X := rightExactFunctor_le_additiveFunctor _ _ _ (M.leftBy X.unmop.unmop).1
    linear_left X := (M.leftBy X.unmop.unmop).2
    linear_right m := ⟨fun f r => (M.leftAt m).2.map_smul f.unmop.unmop r⟩
    leftExact_right m := (exact_of_all_projective _).1
    rightExact_right m := (exact_of_all_projective _).2 }

attribute [local instance] linearRight linearDouble

open DualModuleCategory in
theorem dual_of_single [IsAlgClosed k] [Nonempty (SimpleClass M.carrier)]
    [Subsingleton (SimpleClass M.carrier)] (ff : M.bimodule.flip.rightTranslations.FullyFaithful) :
    (M.bimodule.flip.dualTranslations k).IsEquivalence := by
  let (X : Dᴹᵒᵖᴹᵒᵖ) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k:=k)) X
  have ex : IsExactModuleAction Dᴹᵒᵖ M.carrier := fun _ _ _ => projective_of_semisimple M.semisimple _
  refine M.bimodule.flip.self_dual k ex ?_ ff
  apply indecomposable_of_translate_hom
  intro X Y hx hy
  obtain ⟨i, _, _⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple hx
  let o := Quotient.mk (actionOrbitSetoid k ex) i
  have all (Z : M.carrier) : actionComponent k ex o Z := fun j _ => congrArg _ (Subsingleton.elim j i)
  exact actionComponent.translate_hom k ex o (all X) (all Y) hx hy

end CatLib.FiniteSemisimpleBimoduleCategory
