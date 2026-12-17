/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:55:37 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Associahedron
public import CatLib.GroupTheory.AssociatorCocycle

/-! # Rescaling the associator of a graded tensor bifunctor

A three-cochain defines a new natural associator on the actual graded
category. Its pentagon defect is multiplied by the bar coboundary.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib.TensorReassociation
set_option backward.isDefEq.respectTransparency false

namespace GradedStructure
variable {k : Type*} [Field k] {G : Type*} [Group G] {C : Type*}
  [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  (D : A.GradedStructure k G)

local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

variable (j : G → G → G → kˣ)

/-- Change the associator by `α'(X,Y,Z) = j(x,y,z) • α(X,Y,Z)`. Morphisms
between distinct degrees vanish, so the new associator remains natural. -/
def rescale : TensorReassociation C where
  tensor := A.tensor
  map := A.map
  map_id := A.map_id
  map_comp := A.map_comp
  α X Y Z := j (D.grade X) (D.grade Y) (D.grade Z) • A.α X Y Z
  naturality {X X' Y Y' Z Z'} f g h := by
    by_cases hx : D.grade X = D.grade X'
    · by_cases hy : D.grade Y = D.grade Y'
      · by_cases hz : D.grade Z = D.grade Z'
        · rw [Linear.comp_units_smul, Linear.units_smul_comp, A.naturality, hx, hy, hz]
        · rw [D.orthogonal h hz]
          simp only [D.map_zero_right, zero_comp, comp_zero]
      · rw [D.orthogonal g hy]
        simp only [D.map_zero_left, D.map_zero_right, zero_comp, comp_zero]
    · rw [D.orthogonal f hx]
      simp only [D.map_zero_left, zero_comp, comp_zero]

/-- The rescaled reassociation preserves the grading, tensor bifunctor and
linearity. Its inverse uses the reciprocal scalar. -/
def rescaled : (D.rescale j).GradedStructure k G where
  grade := D.grade
  grade_tensor := D.grade_tensor
  orthogonal := D.orthogonal
  nonempty := D.nonempty
  tensor_nonzero := D.tensor_nonzero
  map_smul := D.map_smul
  map_smul' := D.map_smul'
  map_add := D.map_add
  map_add' := D.map_add'
  iso X Y Z := by
    let := D.iso
    let r := j (D.grade X) (D.grade Y) (D.grade Z)
    change IsIso (r • A.α X Y Z)
    exact ⟨r⁻¹ • inv (A.α X Y Z), by simp, by simp⟩

/-- The component on `(X,Y,Z)` of the new reassociation. -/
theorem rescale_α (X Y Z : C) :
    (D.rescale j).α X Y Z = j (D.grade X) (D.grade Y) (D.grade Z) • A.α X Y Z := rfl

variable {D} {ω : G → G → G → G → kˣ}

/-- The full defect transformation law `ω' = ω * δj`. -/
theorem HasDefect.rescale (h : D.HasDefect ω) (j : G → G → G → kˣ) :
    (D.rescaled j).HasDefect (ω * fourCoboundary j) := by
  intro W X Y Z
  change (j _ _ _ • A.α W X Y) ▷ Z ≫
      (j _ _ _ • A.α W (X ⊗ Y) Z) ≫ W ◁ (j _ _ _ • A.α X Y Z) =
    (ω _ _ _ _ * fourCoboundary j _ _ _ _) •
      ((j _ _ _ • A.α (W ⊗ X) Y Z) ≫ (j _ _ _ • A.α W X (Y ⊗ Z)))
  dsimp only [rescaled, GradedStructure.rescale]
  simp only [D.grade_tensor, D.left_smul, D.right_smul, Linear.units_smul_comp,
    Linear.comp_units_smul, h.eq, smul_smul, fourCoboundary]
  congr 1
  rw [mul_assoc (ω _ _ _ _), mul_comm (j _ _ (_*_)) (j (_*_) _ _), div_mul_cancel]
  ac_rfl

/-- Vanishing of every pentagon after changing the associator is equivalent
to the cochain equation `ω * δj = 1`. -/
theorem HasDefect.rescale_pentagon_iff (h : D.HasDefect ω) :
    (∀ Z, (D.rescale j).PentagonAt Z) ↔ ω * fourCoboundary j = 1 :=
  (h.rescale j).pentagon_iff

end GradedStructure
end CatLib.TensorReassociation
