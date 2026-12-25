/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:49:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Pentagon

/-! # The five cofaces of a ternary automorphism

A quotient along a composite factors as the quotient on its first edge
times the transported quotient on its second edge. This keeps the order
of the factors explicit without any commutation convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {F G H : C ⥤ D}

theorem diff_trans (f f' : F ≅ G) (g g' : G ≅ H) :
    diff (f ≪≫ g) (f' ≪≫ g') =
      diff f f' * Aut.autMulEquivOfIso f.symm (diff g g') := by
  apply Aut.ext
  apply Iso.ext
  simp [diff]

theorem diff_eq_iff (f g g' : F ≅ G) : diff f g = diff f g' ↔ g = g' :=
  (coordinates f).injective.eq_iff

/-- Pull back without transport when the source bracketing is already correct. -/
def onInputs (T : E ⥤ C) (F : C ⥤ D) : Aut F →* Aut (T ⋙ F) :=
  ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj T).mapAut F

variable (A : TensorReassociation C)

/-- Merge the first pair of inputs. -/
def face31 : Aut (three A (𝟭 C)) →* Aut (four A (𝟭 C)) :=
  onInputs (firstTwo A) (three A (𝟭 C))

/-- Append the identity on the last tensor factor. -/
def face34 : Aut (three A (𝟭 C)) →* Aut (four A (𝟭 C)) :=
  addRight A (three A (𝟭 C)) (𝟭 C)

variable [A.Coherent]

/-- Merge the middle pair of inputs. -/
def face32 : Aut (three A (𝟭 C)) →* Aut (four A (𝟭 C)) :=
  pull (middleTwo A) (edge4 (original A).val)

/-- Merge the last pair of inputs. -/
def face33 : Aut (three A (𝟭 C)) →* Aut (four A (𝟭 C)) :=
  pull (lastTwo A) (edge1 (original A).val)

/-- Prepend an identity and transport along the first two edges of the long path. -/
def face30 : Aut (three A (𝟭 C)) →* Aut (four A (𝟭 C)) :=
  (pull (F := (𝟭 C).prod (three A (𝟭 C)) ⋙ pair A) (split C)
    (edge4 (original A).val ≪≫ edge2 (original A).val)).comp
    (addLeft A (three A (𝟭 C)) (𝟭 C))

variable {A}

omit [A.Coherent] in
theorem edge4_diff (u v : Constraint A) :
    diff (edge4 u) (edge4 v) = face34 A (diff u v) :=
  aut_ext fun X => (A.right_comp (u.hom.app X.1) (v.inv.app X.1) X.2).symm

omit [A.Coherent] in
theorem edge0_diff (u v : Constraint A) :
    diff (edge0 u) (edge0 v) = onInputs (split C) _
      (addLeft A (three A (𝟭 C)) (𝟭 C) (diff u v)) :=
  aut_ext fun X => (A.left_comp X.1.1.1 (u.hom.app ((X.1.1.2,X.1.2),X.2))
    (v.inv.app ((X.1.1.2,X.1.2),X.2))).symm

theorem longPath_diff (v : Constraint A) :
    let u := (original A).val
    let a := diff u v
    diff ((edge4 u ≪≫ edge2 u) ≪≫ edge0 u) ((edge4 v ≪≫ edge2 v) ≪≫ edge0 v) =
      face34 A a * face32 A a * face30 A a := by
  dsimp only
  rw [diff_trans, diff_trans, edge4_diff, edge0_diff]
  rfl

theorem shortPath_diff (v : Constraint A) :
    let u := (original A).val
    let a := diff u v
    diff (edge1 u ≪≫ edge3 u) (edge1 v ≪≫ edge3 v) =
      face31 A a * face33 A a := by
  dsimp only
  rw [diff_trans]
  rfl

end CatLib.Twisting
