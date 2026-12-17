/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:31:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.SymmetrizerTrace
public import CatLib.CategoryTheory.Monoidal.TensorSymmetrizer
public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Center.Trace
public import CatLib.TensorCategory.Ribbon.RibbonPivotal

/-! # Symmetric and exterior power traces in a symmetric fusion category

Closing one free strand contributes its dimension. Closing one crossing
contributes the identity. These are the two rules computing
`dim(Symⁿ X)` and `dim(⋀ⁿ X)` in Etingof et al., *Tensor Categories*, §9.9.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- An endomorphism on the open strand can be pulled out of the partial trace. -/
theorem pivotalPartialRight_post (p : PivotalStructure C) {V X : C}
    (a : V ⊗ X ⟶ V ⊗ X) (f : V ⟶ V) :
    pivotalPartialRight p (a ≫ f ▷ X) = pivotalPartialRight p a ≫ f := by
  simp only [pivotalPartialRight, comp_whiskerRight, Category.assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc f, rightUnitor_naturality]

variable [SymmetricCategory C]

/-- The categorical version of `tr₂(flip) = 𝟙`. -/
theorem pivotalPartialRight_symmetry (X : C) :
    pivotalPartialRight (symmetricRibbon C).toBraidingTwist.toPivotal (β_ X X).hom = 𝟙 X := by
  let Y := (Xᘁ : C)
  have e : pivotalCap (symmetricRibbon C).toBraidingTwist.toPivotal X =
      (β_ X Y).hom ≫ ε_ X Y := by
    change (𝟙 X ≫ (drinfeldIso X).hom) ▷ Y ≫ ε_ Y _ = _
    rw [Category.id_comp, drinfeldIso_evaluation]
  have hex := braiding_tensor_right_hom_assoc X X Y ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom)
  simp only [Iso.inv_hom_id_assoc] at hex
  rw [pivotalPartialRight, e, whiskerLeft_comp, Category.assoc (X ◁ (β_ X Y).hom), ← hex,
    braiding_naturality_right_assoc, braiding_tensorUnit_right, ExactPairing.evaluation_coevaluation_assoc]
  simp

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- The dimension given by the symmetric braiding, with trivial twist. -/
abbrev symmetricDimension (X : C) :=
  pivotalDimension k (symmetricRibbon C).toBraidingTwist.toPivotal X

omit [SymmetricCategory C] in
/-- Closing a free tensor factor multiplies the trace by its dimension. -/
theorem pivotalPartialRight_free (p : PivotalStructure C) {V : C} (f : V ⟶ V) (X : C) :
    pivotalPartialRight p (f ▷ X) = pivotalDimension k p X • f := by
  have circle : η_ X (Xᘁ) ≫ pivotalCap p X = pivotalDimension k p X • 𝟙 _ :=
    quantumDimension_asHom k (p.iso.hom.app X)
  have h := pivotalPartialRight_post p (𝟙 (V ⊗ X)) f
  rw [Category.id_comp] at h
  rw [h]
  simp only [pivotalPartialRight, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, circle, MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Iso.inv_hom_id, Category.id_comp]

/-- The symmetric ribbon trace satisfies both Markov rules, with parameter `q = 1`. -/
theorem symmetry_traceRules (X : C) :
    (tensorCrossing X).TraceRules (ribbonTrace k (symmetricRibbon C)) (symmetricDimension k X) 1 where
  cyclic a b := congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    ((symmetricRibbon C).trace_cyclic a b)
  free {V} f := by
    let r := symmetricRibbon C
    have pt : ribbonTrace k r (V ⊗ X) (f ▷ X) =
        ribbonTrace k r V (pivotalPartialRight r.toBraidingTwist.toPivotal (f ▷ X)) :=
      congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (trace_partial_right r.toBraidingTwist.toPivotal (f ▷ X))
    rw [pivotalPartialRight_free k, map_smul, smul_eq_mul] at pt
    exact pt
  crossed {V} f := by
    rw [one_mul]
    let r := symmetricRibbon C
    have pt : ribbonTrace k r ((V ⊗ X) ⊗ X) (rightSwap X V ≫ f ▷ X) =
        ribbonTrace k r (V ⊗ X)
          (pivotalPartialRight r.toBraidingTwist.toPivotal (rightSwap X V ≫ f ▷ X)) :=
      congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (trace_partial_right r.toBraidingTwist.toPivotal (rightSwap X V ≫ f ▷ X))
    rw [pivotalPartialRight_post, rightSwap, pivotalPartialRight_whiskerLeft,
      pivotalPartialRight_symmetry, whiskerLeft_id, Category.id_comp] at pt
    exact pt

end CatLib.FusionCenter
