/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:03:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OneSidedTensor
public import CatLib.CategoryTheory.Monoidal.LaxUnit

/-! # The two unit laws of a lax multiplicative functor are independent

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
Lemma 6.5(a) and Remark 6.7. Collapse both scalar objects to the smaller
scalar, fixing the other two objects. The comparison from the unit and
all tensorators are monic. Even with a gentle multiplicative comparison,
the left unit law holds everywhere while the right one fails.
-/

@[expose] public section
namespace CatLib.OneSidedTensor
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Obj}

private theorem tensor_obj (X Y : Obj) : X ⊗ Y = tensor X Y := rfl
private theorem assoc_bit (X Y Z : Obj) : (α_ X Y Z).hom.bit = (tensor (tensor X Y) Z).live :=
  cast_bit (assoc X Y Z)
private theorem left_bit (X : Obj) : (λ_ X).hom.bit = X.live :=
  (cast_bit (left X)).trans (congrArg Obj.live (left X))
private theorem right_bit (X : Obj) : (ρ_ X).hom.bit = X.live :=
  (cast_bit (right X)).trans (congrArg Obj.live (right X))
private theorem whisker_left (X : Obj) (f : Y ⟶ Z) :
    (X ◁ f).bit = act Y.scalar X.live f.bit := rfl
private theorem whisker_right (f : X ⟶ Y) (Z : Obj) :
    (f ▷ Z).bit = act Z.scalar f.bit Z.live := rfl

/-- Restrict the scalar component to its terminal object. -/
def collapse : Obj ⥤ Obj where
  obj X := ⟨X.scalar, if X.scalar then false else X.live⟩
  map {X Y} f := {
    same := f.same
    bit := if X.scalar then false else f.bit
    src := by cases X.scalar <;> simp; exact f.src
    tgt := by simp only [f.same]; cases Y.scalar <;> simp; exact f.tgt
    fixed := by intro h; change Y.scalar = true at h; simp [f.same, h] }
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    apply Arrow.ext
    simp only [comp_bit, f.same]
    split <;> rfl

@[simp] theorem scalar_obj (X : Obj) : (collapse.obj X).scalar = X.scalar := rfl
@[simp] theorem live_obj (X : Obj) :
    (collapse.obj X).live = if X.scalar then false else X.live := rfl
@[simp] theorem bit_map (f : X ⟶ Y) :
    (collapse.map f).bit = if X.scalar then false else f.bit := rfl

/-- There is a canonical inclusion from the product of the images to
the image of the product. -/
def comparison (X Y : Obj) : collapse.obj X ⊗ collapse.obj Y ⟶ collapse.obj (X ⊗ Y) where
  same := rfl
  bit := (collapse.obj Y).live
  src := by cases h : Y.scalar <;> simp [tensor_obj, tensor, act, h]
  tgt := by cases h : Y.scalar <;> simp [tensor_obj, tensor, act, h]
  fixed := by
    simp only [scalar_obj, tensor_obj, tensor, Bool.and_eq_true]
    rintro ⟨a, b⟩
    simp [a, b]

@[simp] theorem comparison_bit (X Y : Obj) :
    (comparison X Y).bit = (collapse.obj Y).live := rfl

/-- The lax tensorator, defined independently of any unit equation. -/
def lax : LaxTensorator collapse where
  μ := comparison
  natural_left f Z := by
    apply Arrow.ext
    cases h : Z.scalar <;> simp [whisker_right, tensor_obj, tensor, act, h]
  natural_right {Y Z} X f := by
    apply Arrow.ext
    cases h : Y.scalar <;>
      simp [whisker_left, tensor_obj, tensor, act, ← f.same, h, f.src_bit, f.tgt_bit]
  assoc X Y Z := by
    apply Arrow.ext
    cases h : Z.scalar <;>
      simp [whisker_left, whisker_right, assoc_bit, tensor_obj, tensor, act, h]

/-- The monic map from the unit. -/
def inclusion : 𝟙_ Obj ⟶ collapse.obj (𝟙_ Obj) := ⟨rfl, false, by simp, by simp, fun _ => rfl⟩

theorem inclusion_mono : Mono inclusion where
  right_cancellation g h _ := Arrow.ext ((g.fixed rfl).trans (h.fixed rfl).symm)

/-- All components of the tensorator are monomorphisms. -/
theorem comparison_mono (X Y : Obj) : Mono (lax.μ X Y) := by
  have h : (lax.μ X Y).bit = (collapse.obj X ⊗ collapse.obj Y).live := by
    cases hy : Y.scalar <;> simp [lax, tensor_obj, tensor, act, hy]
  constructor
  intro W g k e
  apply Arrow.ext
  have hh := congrArg Arrow.bit e
  rwa [comp_bit, comp_bit, h, g.tgt_bit, k.tgt_bit] at hh

/-- Every left constraint is preserved. -/
theorem left_law (X : Obj) :
    inclusion ▷ collapse.obj X ≫ lax.left X = (λ_ (collapse.obj X)).hom := by
  apply Arrow.ext
  cases h : X.scalar <;>
    simp [LaxTensorator.left, lax, whisker_right, left_bit, tensor_obj, tensor, act, h]

/-- The image of the unit admits no parallel distinct incoming arrows. -/
private theorem unique_to_unit (f g : X ⟶ collapse.obj (𝟙_ Obj)) : f = g :=
  Arrow.ext ((f.fixed rfl).trans (g.fixed rfl).symm)

/-- The comparison is a gentle semigroup homomorphism. -/
theorem gentle : GentleUnit lax.mul inclusion :=
  .of_unit_laws (left_law _) (unique_to_unit _ _)

/-- The pointed two-element set in the non-scalar component. -/
def witness : Obj := ⟨false, true⟩

/-- Right tensoring by the smaller scalar annihilates the non-basepoint. -/
theorem right_fails :
    collapse.obj witness ◁ inclusion ≫ lax.right witness ≠ (ρ_ (collapse.obj witness)).hom := by
  intro h
  have hh := congrArg Arrow.bit h
  rw [right_bit] at hh
  exact Bool.false_ne_true hh

/-- The right component of the tensorator is not epic. -/
theorem not_epi : ¬ Epi (lax.μ witness (𝟙_ Obj)) := by
  intro h
  let z : collapse.obj (witness ⊗ 𝟙_ Obj) ⟶ collapse.obj (witness ⊗ 𝟙_ Obj) :=
    ⟨rfl, false, by simp, by simp, by decide⟩
  have hz : z = 𝟙 _ := (cancel_epi (lax.μ witness (𝟙_ Obj))).mp (Arrow.ext rfl)
  exact Bool.false_ne_true (congrArg Arrow.bit hz)

/-- This is the missing step in the monicity argument. Tensoring the
monomorphism on its left need not preserve monicity. -/
theorem whisker_not_mono : ¬ Mono (collapse.obj witness ◁ inclusion) := by
  intro h
  have := comparison_mono witness (𝟙_ Obj)
  have : Mono (collapse.obj witness ◁ inclusion ≫ lax.right witness) := by
    unfold LaxTensorator.right
    infer_instance
  exact right_fails (GentleUnit.right_of_mono _ (lax.right_assoc witness) gentle.mul this)

/-- Kock 6.5(a) and 6.7. All the monicity hypotheses and even all the
left equations hold, yet a right equation and its epi condition fail. -/
theorem one_sided :
    GentleUnit lax.mul inclusion ∧ Mono inclusion ∧ (∀ X Y, Mono (lax.μ X Y)) ∧
      (∀ X, inclusion ▷ collapse.obj X ≫ lax.left X = (λ_ (collapse.obj X)).hom) ∧
      ¬ Epi (lax.μ witness (𝟙_ Obj)) ∧
      collapse.obj witness ◁ inclusion ≫ lax.right witness ≠ (ρ_ (collapse.obj witness)).hom :=
  ⟨gentle, inclusion_mono, comparison_mono, left_law, not_epi, right_fails⟩

end CatLib.OneSidedTensor
