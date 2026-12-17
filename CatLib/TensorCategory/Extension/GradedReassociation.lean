/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:52:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PentagonInduction
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Module.Torsion.Field

/-! # Graded tensor products before the pentagon

Work on the category of homogeneous objects, where different components
have only zero maps. An object carries a degree, so the zero object may
occur once in each component. The tensor bifunctor is bilinear and the
reassociation maps are natural isomorphisms. No pentagon is assumed.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.TensorReassociation
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] (A : TensorReassociation C)

/-- Bifunctoriality in both variables carries isomorphisms to isomorphisms. -/
instance map_isIso {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    IsIso (A.map f g) :=
  ⟨A.map (inv f) (inv g), by rw [A.map_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, A.map_id],
    by rw [A.map_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, A.map_id]⟩

/-- A faithful grading on a linear tensor bifunctor with invertible
reassociation. Every degree has a nonzero object, and a tensor product
of nonzero objects stays nonzero. -/
structure GradedStructure (k G : Type*) [Field k] [Group G] [Preadditive C] [Linear k C] where
  /-- The component of a homogeneous object. -/
  grade : C → G
  grade_tensor (X Y : C) : grade (A.tensor X Y) = grade X * grade Y
  orthogonal {X Y : C} (f : X ⟶ Y) (h : grade X ≠ grade Y) : f = 0
  nonempty (g : G) : ∃ X, grade X = g ∧ 𝟙 X ≠ 0
  tensor_nonzero {X Y : C} (hx : 𝟙 X ≠ 0) (hy : 𝟙 Y ≠ 0) : 𝟙 (A.tensor X Y) ≠ 0
  iso (X Y Z : C) : IsIso (A.α X Y Z)
  map_smul {X X' Y Y' : C} (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    A.map (r • f) g = r • A.map f g
  map_smul' {X X' Y Y' : C} (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    A.map f (r • g) = r • A.map f g
  map_add {X X' Y Y' : C} (f f' : X ⟶ X') (g : Y ⟶ Y') :
    A.map (f + f') g = A.map f g + A.map f' g
  map_add' {X X' Y Y' : C} (f : X ⟶ X') (g g' : Y ⟶ Y') :
    A.map f (g + g') = A.map f g + A.map f g'

namespace GradedStructure
variable {k : Type*} [Field k] {G : Type*} [Group G] {C : Type*}
  [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  (D : A.GradedStructure k G)

local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

include D in
theorem left_smul (W : C) {X Y : C} (r : kˣ) (f : X ⟶ Y) :
    W ◁ (r • f) = r • W ◁ f := D.map_smul' r.val _ f

include D in
theorem right_smul {X Y : C} (r : kˣ) (f : X ⟶ Y) (W : C) :
    (r • f) ▷ W = r • f ▷ W := D.map_smul r.val f _

include D in
theorem map_zero_left {X X' Y Y' : C} (g : Y ⟶ Y') :
    A.map (0 : X ⟶ X') g = 0 := by
  simpa using D.map_smul (0 : k) (0 : X ⟶ X') g

include D in
theorem map_zero_right {X X' Y Y' : C} (f : X ⟶ X') :
    A.map f (0 : Y ⟶ Y') = 0 := by
  simpa using D.map_smul' (0 : k) f (0 : Y ⟶ Y')

/-- The long path around every pentagon is `ω(a,b,c,d)` times the short path.
This records a scalar defect and does not require a cocycle equation. -/
def HasDefect (ω : G → G → G → G → kˣ) : Prop :=
  ∀ W X Y Z : C, A.α W X Y ▷ Z ≫ A.α W (X ⊗ Y) Z ≫ W ◁ A.α X Y Z =
    ω (D.grade W) (D.grade X) (D.grade Y) (D.grade Z) •
      (A.α (W ⊗ X) Y Z ≫ A.α W X (Y ⊗ Z))

variable {D} {ω : G → G → G → G → kˣ}

@[reassoc] theorem HasDefect.eq (h : D.HasDefect ω) (W X Y Z : C) :
    A.α W X Y ▷ Z ≫ A.α W (X ⊗ Y) Z ≫ W ◁ A.α X Y Z =
      ω (D.grade W) (D.grade X) (D.grade Y) (D.grade Z) •
        (A.α (W ⊗ X) Y Z ≫ A.α W X (Y ⊗ Z)) := h W X Y Z

/-- Testing on four nonzero homogeneous objects proves uniqueness of the scalar. -/
theorem HasDefect.unique {η : G → G → G → G → kˣ} (h : D.HasDefect ω) (h' : D.HasDefect η) :
    ω = η := by
  funext a b c d
  obtain ⟨W,rfl,hw⟩ := D.nonempty a
  obtain ⟨X,rfl,hx⟩ := D.nonempty b
  obtain ⟨Y,rfl,hy⟩ := D.nonempty c
  obtain ⟨Z,rfl,hz⟩ := D.nonempty d
  let := D.iso
  have nz : A.α (W ⊗ X) Y Z ≫ A.α W X (Y ⊗ Z) ≠ 0 := by
    intro eq
    apply D.tensor_nonzero (D.tensor_nonzero (D.tensor_nonzero hw hx) hy) hz
    exact (cancel_mono (A.α (W ⊗ X) Y Z ≫ A.α W X (Y ⊗ Z))).mp (by simpa using eq)
  exact Units.ext (smul_left_injective k nz ((h W X Y Z).symm.trans (h' W X Y Z)))

/-- Ordinary pentagon coherence is exactly the trivial scalar defect. -/
theorem HasDefect.pentagon_iff (h : D.HasDefect ω) :
    (∀ Z, A.PentagonAt Z) ↔ ω = 1 := by
  refine ⟨fun p => h.unique (fun W X Y Z => ?_), ?_⟩
  · simpa using p Z W X Y
  · rintro rfl Z W X Y
    simpa using h W X Y Z

end GradedStructure
end CatLib.TensorReassociation
