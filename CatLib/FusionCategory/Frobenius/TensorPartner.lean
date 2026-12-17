/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:59:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DualFrames
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Assembling right partners by reversing the two factors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {I : Type} {L : I → C}
namespace Partner
variable {i j : FusionTree I} (a : Partner L i) (b : Partner L j)

def tensor : Partner L (node i j) where
  word := node b.word a.word
  duality := by
    let := a.duality
    let := b.duality
    exact ExactPairing.tensor (X₁ := i.obj L) (X₂ := j.obj L)
      (Y₁ := a.word.obj L) (Y₂ := b.word.obj L)

local notation "U" => i.obj L
local notation "V" => j.obj L
local notation "R" => a.word.obj L
local notation "T" => b.word.obj L

theorem tensor_cup :
    (a.tensor b).duality.coevaluation' =
      a.duality.coevaluation' ≫ (ρ_ U).inv ▷ R ≫ (U ◁ b.duality.coevaluation') ▷ R ≫
      (α_ U (V ⊗ T) R).hom ≫ U ◁ (α_ V T R).hom ≫ (α_ U V (T ⊗ R)).inv := by
  let := a.duality
  let := b.duality
  change η_ (U ⊗ V) (T ⊗ R) = _
  rw [ExactPairing.tensor_coevaluation]
  monoidal

theorem tensor_eval :
    (a.tensor b).duality.evaluation' =
      (α_ T R (U ⊗ V)).hom ≫ T ◁ (α_ R U V).inv ≫
      T ◁ (a.duality.evaluation' ▷ V) ≫ T ◁ (λ_ V).hom ≫ b.duality.evaluation' := by
  let := a.duality
  let := b.duality
  change ε_ (U ⊗ V) (T ⊗ R) = _
  rw [ExactPairing.tensor_evaluation]
  monoidal

def extend (s : ∀ i : I, Partner L (leaf i)) : ∀ i, Partner L i
  | .leaf i => s i
  | .node i j => (extend s i).tensor (extend s j)

end Partner
end CatLib.Frobenius.FusionTree
