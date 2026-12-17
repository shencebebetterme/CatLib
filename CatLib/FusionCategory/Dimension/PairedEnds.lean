/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:51:50 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.EvaluationGram
public import CatLib.FusionCategory.Center.DominantMorita
public import CatLib.TensorCategory.Module.DualIndecomposable

/-! # Internal ends on the two sides of a Morita module

A simple module object has the same squared normalized dimension on
the two sides. Evaluation of simple endofunctors also identifies the
dimensions of the endomorphism spaces of the two internal ends.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Frobenius.Local ModuleInternalHom
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

universe u v w
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ] [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (sm : ∀ m : M, IsFiniteSemisimple m)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))
local notation "D" => DualModuleCategory C M ℂ

include sm im in
theorem paired_ends (m : SimpleClass M) {A : C} (q : ModuleInternalHom C m.rep m.rep A)
    {B : D} (r : ModuleInternalHom D m.rep m.rep B) :
    letI := fusion ℂ sm im
    letI := (fusion ℂ sm im).rigid
    fusionFPDim ℂ B = fusionFPDim ℂ A ∧
      Module.finrank ℂ (B ⟶ B) = Module.finrank ℂ (A ⟶ A) := by
  let ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple sm _
  let := fusion ℂ sm im
  let := (fusion ℂ sm im).rigid
  let := linearModuleCategory ℂ ex
  let := SimpleClass.fintype ℂ M
  let := SimpleClass.fintype ℂ D
  constructor
  · let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    have ir : IsIndecomposableSemisimpleAction (C := D) (M := M) := by
      apply indecomposable_of_simple_quotients sm
      intro i j
      exact exists_translate_epi_of_nonzero (C := C) ℂ i.rep j.rep (Simple.not_isZero _)
    obtain ⟨d,⟨hd,norm⟩,_⟩ := existsUnique_moduleFPDimension ℂ im sm
    have h : IsModuleFPDimension (C := D) ℂ d :=
      ⟨hd.simple_pos,hd.sum,dimension_evaluation hd sm im norm⟩
    exact (internalEnd_fpDim h ir sm (norm.trans (globalFPDim ℂ sm im).symm) r).trans
      (internalEnd_fpDim hd im sm norm q).symm
  · let : (actionRight C m.rep).Additive := Functor.additive_of_preserves_binary_products _
    let : (actionRight D m.rep).Additive := Functor.additive_of_preserves_binary_products _
    have val (i : SimpleClass D) : Module.finrank ℂ (i.rep ⟶ B) =
        Module.finrank ℂ (m.rep ⟶ i.rep.unmop.obj.toFunctor.obj m.rep) :=
      (actingHomLinearEquiv ℂ r i.rep).finrank_eq.trans
        ((sm _).finrank_simple_swap ℂ m).symm
    have b := hom_finrank_map_eq_sum_simples ℂ (𝟭 D) B B
    change Module.finrank ℂ (B ⟶ B) = ∑ i : SimpleClass D, Module.finrank ℂ (i.rep ⟶ B) *
      Module.finrank ℂ (B ⟶ i.rep) at b
    simp_rw [← simple_hom_finrank_swap ℂ _ B, val] at b
    exact (b.trans (evaluation_gram sm im m.rep q m m)).trans
      (((sm _).finrank_simple_swap ℂ m).trans (actingHomLinearEquiv ℂ q A).finrank_eq.symm)

end CatLib.DualModuleCategory
