/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:55:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Representing
public import CatLib.FusionCategory.Frobenius.NestedEvaluationTrace

/-! # Two-sided action on the diagonal object

The action of §8.1 of Hexagon 2612.01644v2 is determined on each
summand by inserting the evaluation of that summand into the evaluation
of the acting object. Naturality extends the defining identity to every
external pair. The scalar action on the columns of §8.2 follows by
testing on the summands.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalPreadditive MonoidalOpposite FusionCenter Limits
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe l v
variable (k : Type l) [Field k] [IsAlgClosed k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E] [Fintype (SimpleClass C)]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj
local notation "B" => obj k T
local notation "H" => pair k T
variable {X Y U V : C}

/-- A single summand of the defining action. -/
def component (U : C) (i : SimpleClass C) : H U ⊗ H i.rep ⟶ B :=
  μ (J) ((Uᘁ : C), mop U) ((i.repᘁ : C), mop i.rep) ≫
    (evaluate k T ((Uᘁ : C) ⊗ (i.repᘁ : C)) (i.rep ⊗ U)).symm
      (nestedEvaluation U (ε_ i.rep (i.repᘁ)))

def action (U : C) : H U ⊗ B ⟶ B := ∑ i, H U ◁ π k T i ≫ component k T U i

@[reassoc]
theorem action_component (U : C) (i : SimpleClass C) :
    H U ◁ ι k T i ≫ action k T U = component k T U i := by
  rw [action, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← Category.assoc, ← whiskerLeft_comp, ι, π, biproduct.ι_π_self, whiskerLeft_id,
      Category.id_comp]
  · intro j _ hj
    rw [← Category.assoc, ← whiskerLeft_comp, ι, π, biproduct.ι_π_ne _ (Ne.symm hj)]
    simp
  · simp

omit [IsAlgClosed k] [T.tensor.obj.Monoidal] in
theorem left_ext {W Z : E} {a b : W ⊗ B ⟶ Z}
    (h : ∀ i, W ◁ ι k T i ≫ a = W ◁ ι k T i ≫ b) : a = b := by
  have eq : ∑ i, W ◁ π k T i ≫ W ◁ ι k T i = 𝟙 (W ⊗ B) := by
    simp only [← whiskerLeft_comp, ← whiskerLeft_sum, total, whiskerLeft_id]
  calc
    a = (∑ i, W ◁ π k T i ≫ W ◁ ι k T i) ≫ a := by rw [eq, Category.id_comp]
    _ = (∑ i, W ◁ π k T i ≫ W ◁ ι k T i) ≫ b := by
      simp only [Preadditive.sum_comp, Category.assoc, h]
    _ = b := by rw [eq, Category.id_comp]

/-- Restrict the action to a map from an arbitrary external pair. -/
def actOn (U : C) (f : (J).obj (X, mop Y) ⟶ B) :
    (J).obj ((Uᘁ : C) ⊗ X, mop (Y ⊗ U)) ⟶ B :=
  δ (J) ((Uᘁ : C), mop U) (X, mop Y) ≫ H U ◁ f ≫ action k T U

theorem actOn_pure (U : C) (i : SimpleClass C) (x : X ⟶ (i.repᘁ : C)) (y : Y ⟶ i.rep) :
    actOn k T U ((J).map (x ×ₘ y.mop) ≫ ι k T i) =
      (J).map (((Uᘁ : C) ◁ x) ×ₘ (y ▷ U).mop) ≫
        (evaluate k T ((Uᘁ : C) ⊗ (i.repᘁ : C)) (i.rep ⊗ U)).symm
          (nestedEvaluation U (ε_ i.rep (i.repᘁ))) := by
  rw [actOn, whiskerLeft_comp, Category.assoc, action_component, component,
    μ_natural_right_assoc, δ_μ_assoc]
  rfl

theorem evaluate_actOn (U : C) (f : (J).obj (X, mop Y) ⟶ B) :
    evaluate k T ((Uᘁ : C) ⊗ X) (Y ⊗ U) (actOn k T U f) =
      nestedEvaluation U (evaluate k T X Y f) := by
  induction f using hom_induction k T with
  | zero => simp [actOn, nestedEvaluation, innerContraction, monoidalComp]
  | add f g hf hg =>
    simp only [actOn, whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      map_add] at hf hg ⊢
    rw [hf, hg]
    simp [nestedEvaluation, innerContraction, monoidalComp,
      Preadditive.add_comp, Preadditive.comp_add]
  | pure i x y =>
    rw [actOn_pure, evaluate_natural, LinearEquiv.apply_symm_apply, evaluate_pure,
      nestedEvaluation_natural]

omit [T.tensor.obj.Monoidal] in
theorem evaluate_ι (i : SimpleClass C) :
    evaluate k T (i.repᘁ : C) i.rep (ι k T i) = ε_ i.rep (i.repᘁ) := by
  rw [← insert_rep, evaluate_insert]

theorem action_columns (U : C) (f : 𝟙_ C ⟶ (Uᘁ : C)) (g : 𝟙_ C ⟶ U)
    (i : SimpleClass C) :
    ι k T i ≫ (λ_ B).inv ≫ (ε (J) ≫ (J).map (f ×ₘ g.mop)) ▷ B ≫ action k T U =
      (J).map ((((λ_ (i.repᘁ : C)).inv ≫ f ▷ (i.repᘁ : C))) ×ₘ
        ((ρ_ i.rep).inv ≫ i.rep ◁ g).mop) ≫
        (evaluate k T ((Uᘁ : C) ⊗ (i.repᘁ : C)) (i.rep ⊗ U)).symm
          (nestedEvaluation U (ε_ i.rep (i.repᘁ))) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, action_component,
    component, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    left_unitality_inv_assoc, ← CategoryTheory.Functor.map_comp_assoc]
  rfl

/-- The test column acts on the entire representing object by the
pivotal trace of the composite, with no scalar-action assumption. -/
theorem action_diagonalTest (p : PivotalStructure C) (hp : p.IsSpherical)
    (f g : V ⟶ V) :
    (λ_ B).inv ≫ (ε (J) ≫ (J).map
      (dualTestColumn (diagonalRow f) ×ₘ (diagonalColumn p g).mop)) ▷ B ≫
        action k T ((Vᘁ : C) ⊗ V) =
    comparisonTrace k p.iso V (f ≫ g) • 𝟙 B := by
  apply biproduct.hom_ext'
  intro i
  change ι k T i ≫ _ = ι k T i ≫ _
  rw [action_columns, Linear.comp_smul, Category.comp_id]
  apply (evaluate k T (i.repᘁ : C) i.rep).injective
  rw [evaluate_natural, LinearEquiv.apply_symm_apply, map_smul, evaluate_ι,
    nestedEvaluation_diagonalTest k p hp]

/-- The action decomposes with respect to any split family of
columns and rows. This is the single-word expansion of Lemma 8.2. -/
theorem action_sum (U : C) {I : Type*} [Fintype I] (W : I → C)
    (b : ∀ i, W i ⟶ U) (a : ∀ i, U ⟶ W i) (h : ∑ i, a i ≫ b i = 𝟙 U) :
    ∑ i, (J).map ((b i)ᘁ ×ₘ (a i).mop) ▷ B ≫ action k T (W i) = action k T U := by
  apply left_ext k T
  intro j
  apply (cancel_epi (δ (J) ((Uᘁ : C), mop U) ((j.repᘁ : C), mop j.rep))).mp
  apply (evaluate k T ((Uᘁ : C) ⊗ (j.repᘁ : C)) (j.rep ⊗ U)).injective
  rw [Preadditive.comp_sum, Preadditive.comp_sum, map_sum]
  have term (i : I) :
      δ (J) ((Uᘁ : C), mop U) ((j.repᘁ : C), mop j.rep) ≫ H U ◁ ι k T j ≫
        (J).map ((b i)ᘁ ×ₘ (a i).mop) ▷ B ≫ action k T (W i) =
      (J).map (((b i)ᘁ ▷ (j.repᘁ : C)) ×ₘ (j.rep ◁ a i).mop) ≫
        actOn k T (W i) (ι k T j) := by
    rw [whisker_exchange_assoc, δ_natural_left_assoc]
    rfl
  simp only [term, evaluate_natural, evaluate_actOn]
  exact nestedEvaluation_sum U (evaluate k T _ _ (ι k T j)) W b a h |>.trans
    (evaluate_actOn k T U (ι k T j)).symm

end CatLib.Frobenius.DiagonalObject
