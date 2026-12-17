/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:54:35 +08:00
-/
module

public import CatLib.TensorCategory.Extension.GradedReassociation
public import CatLib.GroupTheory.FourCocycle

/-! # The six pentagons on five objects

The three square faces of the associahedron commute by naturality. Its six
pentagonal faces therefore give precisely the degree-four cocycle equation
for the scalar defect. Compare Etingof, Nikshych and Ostrik, *Fusion categories
and homotopy theory*, §8.5.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.TensorReassociation
set_option backward.isDefEq.respectTransparency false

namespace GradedStructure.HasDefect
variable {k : Type*} [Field k] {G : Type*} [Group G] {C : Type*}
  [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  {D : A.GradedStructure k G} {ω : G → G → G → G → kˣ} (h : D.HasDefect ω)

local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

include h

/-- Reverse a pentagonal face, introducing the reciprocal scalar. -/
@[reassoc] theorem reverse (W X Y Z : C) :
    A.α (W ⊗ X) Y Z ≫ A.α W X (Y ⊗ Z) =
      (ω (D.grade W) (D.grade X) (D.grade Y) (D.grade Z))⁻¹ •
        (A.α W X Y ▷ Z ≫ A.α W (X ⊗ Y) Z ≫ W ◁ A.α X Y Z) := by
  rw [h.eq, inv_smul_smul]

/-- The reverse pentagon tensored on the left by `W`. -/
theorem left_face (W X Y Z T : C) :
    W ◁ A.α (X ⊗ Y) Z T ≫ W ◁ A.α X Y (Z ⊗ T) =
      (ω (D.grade X) (D.grade Y) (D.grade Z) (D.grade T))⁻¹ •
        (W ◁ (A.α X Y Z ▷ T) ≫ W ◁ A.α X (Y ⊗ Z) T ≫ W ◁ X ◁ A.α Y Z T) := by
  simpa only [D.left_smul, A.left_comp] using congrArg (A.left W) (h.reverse X Y Z T)

/-- The forward pentagon tensored on the right by `T`. -/
@[reassoc] theorem right_face (W X Y Z T : C) :
    (A.α W X Y ▷ Z) ▷ T ≫ A.α W (X ⊗ Y) Z ▷ T ≫ (W ◁ A.α X Y Z) ▷ T =
      ω (D.grade W) (D.grade X) (D.grade Y) (D.grade Z) •
        (A.α (W ⊗ X) Y Z ▷ T ≫ A.α W X (Y ⊗ Z) ▷ T) := by
  simpa only [D.right_smul, A.right_comp] using congrArg (fun f => A.right f T) (h W X Y Z)

set_option maxHeartbeats 700000 in
/-- Commuting the six faces gives two scalar multiples of the same composite.
The comparison remains valid on zero objects, before cancellation. -/
theorem six_faces (W X Y Z T : C) :
    let f := A.α ((W ⊗ X) ⊗ Y) Z T ≫ A.α (W ⊗ X) Y (Z ⊗ T) ≫ A.α W X (Y ⊗ (Z ⊗ T))
    ω (D.grade W) (D.grade X) (D.grade Y) (D.grade (Z ⊗ T)) • f =
      (ω (D.grade W) (D.grade (X ⊗ Y)) (D.grade Z) (D.grade T))⁻¹ •
      (ω (D.grade X) (D.grade Y) (D.grade Z) (D.grade T))⁻¹ •
      ω (D.grade W) (D.grade X) (D.grade Y) (D.grade Z) •
      ω (D.grade W) (D.grade X) (D.grade (Y ⊗ Z)) (D.grade T) •
      ω (D.grade (W ⊗ X)) (D.grade Y) (D.grade Z) (D.grade T) • f := by
  dsimp only
  rw [← Linear.comp_units_smul, ← h.eq W X Y (Z ⊗ T), ← A.naturality_first_assoc,
    h.reverse_assoc W (X ⊗ Y) Z T]
  simp only [Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul]
  rw [h.left_face W X Y Z T, Linear.comp_units_smul, Linear.comp_units_smul,
    Linear.comp_units_smul, ← A.naturality_middle_assoc, h.right_face_assoc W X Y Z T]
  simp only [Category.assoc, Linear.units_smul_comp]
  rw [h.eq_assoc W X (Y ⊗ Z) T]
  simp only [Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul]
  rw [← A.naturality_last, h.eq_assoc (W ⊗ X) Y Z T]
  simp only [Category.assoc, Linear.units_smul_comp]

/-- A scalar pentagon defect on all homogeneous objects is a genuine
`4`-cocycle. Nonvanishing is only used to cancel the final fivefold product. -/
theorem cocycle : IsFourCocycle ω := by
  intro a b c d e
  obtain ⟨W,rfl,hw⟩ := D.nonempty a
  obtain ⟨X,rfl,hx⟩ := D.nonempty b
  obtain ⟨Y,rfl,hy⟩ := D.nonempty c
  obtain ⟨Z,rfl,hz⟩ := D.nonempty d
  obtain ⟨T,rfl,ht⟩ := D.nonempty e
  let := D.iso
  let f := A.α ((W ⊗ X) ⊗ Y) Z T ≫ A.α (W ⊗ X) Y (Z ⊗ T) ≫ A.α W X (Y ⊗ (Z ⊗ T))
  have nz : f ≠ 0 := by
    intro eq
    apply D.tensor_nonzero (D.tensor_nonzero (D.tensor_nonzero (D.tensor_nonzero hw hx) hy) hz) ht
    exact (cancel_mono f).mp (by simpa using eq)
  have q := h.six_faces W X Y Z T
  simp only [D.grade_tensor, smul_smul] at q
  have eq := Units.ext (smul_left_injective k nz q)
  rw [eq]
  group
  ac_rfl

end GradedStructure.HasDefect
end CatLib.TensorReassociation
