/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:38:32 +08:00
-/
module

public import CatLib.FusionCategory.Braid.GeneratorComparison
public import CatLib.CategoryTheory.Monoidal.TensorLinkPowers

/-! # Testing the braiding on an even power of a generator

Two negative crossing equations cancel by the hexagon. If every simple
is a retract of a fixed even tensor power, the resulting signed test on
the generator is sufficient for the full braiding equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreservesCrossing
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal TensorLink
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section
variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [Preadditive D] [MonoidalPreadditive D]
    (F : C ⥤ D) [F.Monoidal] {X Y Z : C}

/-- The two factors may each intertwine the braiding up to a minus sign. -/
theorem tensor_left_of_neg
    (h : μ F X Z ≫ F.map (β_ X Z).hom = -((β_ (F.obj X) (F.obj Z)).hom ≫ μ F Z X))
    (g : μ F Y Z ≫ F.map (β_ Y Z).hom = -((β_ (F.obj Y) (F.obj Z)).hom ≫ μ F Z Y)) :
    PreservesCrossing F (X ⊗ Y) Z := by
  have l (W : D) : W ◁ μ F Y Z ≫ W ◁ F.map (β_ Y Z).hom =
      -(W ◁ (β_ (F.obj Y) (F.obj Z)).hom ≫ W ◁ μ F Z Y) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp,g]
    exact (tensorLeft W).map_neg
  have r (W : D) : μ F X Z ▷ W ≫ F.map (β_ X Z).hom ▷ W =
      -((β_ (F.obj X) (F.obj Z)).hom ▷ W ≫ μ F Z X ▷ W) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight,h]
    exact (tensorRight W).map_neg
  unfold PreservesCrossing
  apply (cancel_epi (μ F X Y ▷ F.obj Z)).mp
  rw [braiding_tensor_left_hom, F.map_comp, F.map_comp, F.map_comp, F.map_comp]
  simp only [Category.assoc, associativity_assoc, ← μ_natural_right_assoc,
    reassoc_of% l, associativity_inv_assoc, ← μ_natural_left_assoc, reassoc_of% r,
    Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    associativity, braiding_naturality_left_assoc, braiding_tensor_left_hom]
end

variable {k : Type*} [Field k] {C D : Type*}
    [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Category* D] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive]

/-- A crossing with two successive factors on the left suffices if one
even power covers the simples. -/
theorem of_even_power {X : C} (n : ℕ)
    (cover : ∀ i : SimpleClass C, Nonempty (Retract i.rep (tower X (n+n))))
    (h : PreservesCrossing F (X ⊗ X) X) (Y Z : C) : PreservesCrossing F Y Z := by
  have even (m : ℕ) : PreservesCrossing F (tower X (m+m)) X := by
    induction m with
    | zero => exact unit_left _ _
    | succ m ih =>
      rw [show m+1+(m+1) = m+m+2 by omega]
      let a := α_ (tower X (m+m)) X X
      exact (ih.tensor_left h).retract a.hom a.inv a.hom_inv_id (𝟙 X) (𝟙 X) (Category.id_comp _)
  have all (m : ℕ) : PreservesCrossing F (tower X (n+n)) (tower X m) := by
    induction m with
    | zero => exact unit_right _ _
    | succ m ih => exact ih.tensor_right (even n)
  exact of_family F (fun _ : Unit => tower X (n+n)) (fun i => ⟨(),cover i⟩)
    (fun _ _ => all _) Y Z

end CatLib.PreservesCrossing
