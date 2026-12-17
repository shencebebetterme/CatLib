/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:45:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DualFrames
public import CatLib.FusionCategory.Frobenius.SumUnitors

/-! # Integral cups and evaluations for dual sum frames -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C] {X Y Z : C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace Paired

theorem cup {C : Type*} [Category* C] [MonoidalCategory C] {X Y A B : C}
    (a : ExactPairing X A) (b : ExactPairing Y B) (f : X ⟶ Y) :
    b.coevaluation' ≫ Y ◁ mate a b f = a.coevaluation' ≫ f ▷ A :=
  @coevaluation_comp_rightAdjointMate C _ _ X Y
    (@HasRightDual.mk C _ _ X A a) (@HasRightDual.mk C _ _ Y B b) f

end Paired

namespace SumFrame

variable (t : ∀ i, Partner L i) {u : FusionTree I} (e : u.obj L ≅ 𝟙_ C)

structure DualBounds (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) : Prop where
  cup : ∀ i, a.sizes w u (node i (t i).word) (e.hom ≫ (t i).duality.coevaluation') ≤ 1
  eval : ∀ i, a.sizes w (node (t i).word i) u ((t i).duality.evaluation' ≫ e.inv) ≤ 1

variable (x : SumFrame L X) (b : ExactPairing X Y)

theorem cup_entry (i j) :
    b.coevaluation' ≫ (x.π i ⊗ₘ (dual t x b).π j) =
      (t (x.label j)).duality.coevaluation' ≫
        (x.ι j ≫ x.π i) ▷ (t (x.label j)).word.obj L := by
  dsimp only [dual]
  rw [tensorHom_def',← Category.assoc,Paired.cup,Category.assoc,comp_whiskerRight]

theorem eval_entry (i j) :
    ((dual t x b).ι i ⊗ₘ x.ι j) ≫ b.evaluation' =
      (t (x.label i)).word.obj L ◁ (x.ι j ≫ x.π i) ≫ (t (x.label i)).duality.evaluation' := by
  dsimp only [dual]
  rw [tensorHom_def',Category.assoc,Paired.eval,whiskerLeft_comp,Category.assoc]

variable {t e} (c : DualBounds t e a w)
include c

theorem cup_le : norm (unit e) (tensor x (dual t x b)) a w b.coevaluation' ≤ 1 := by
  rw [norm_le_iff]
  intro _ j
  dsimp only [BlockFrame.entry,tensor,unit,along,one]
  rw [Category.id_comp,cup_entry]
  generalize pair x (dual t x b) j = v
  obtain ⟨i,j⟩ := v
  by_cases h : j = i
  · subst j
    rw [x.diag,id_whiskerRight,Category.comp_id]
    exact c.cup _
  · rw [x.off j i h]
    simp [Lattice.sizes,basisSize]

theorem eval_le : norm (tensor (dual t x b) x) (unit e) a w b.evaluation' ≤ 1 := by
  rw [norm_le_iff]
  intro i _
  dsimp only [BlockFrame.entry,tensor,unit,along,one]
  rw [Category.comp_id,← Category.assoc,eval_entry]
  generalize pair (dual t x b) x i = v
  obtain ⟨i,j⟩ := v
  by_cases h : j = i
  · subst j
    rw [x.diag,whiskerLeft_id,Category.id_comp]
    exact c.eval _
  · rw [x.off j i h]
    simp [Lattice.sizes,basisSize]

end SumFrame
end CatLib.Frobenius.FusionTree
