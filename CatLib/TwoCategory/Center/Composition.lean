/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:59:15 +08:00
-/
module

public import CatLib.TwoCategory.Center.Comparison
public import CatLib.TwoCategory.Center.Tensor

/-! # Composition of two-sided endofunctors

Use diagram order. In the second summand of the compositor one must
evaluate at the images of the indices under the first endofunctor.
Extension from a central object preserves this product strictly.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
open Bicategory.Prod
set_option backward.isDefEq.respectTransparency false

variable {G H J K : Type*} [Group G] [Group H] [Group J] [AddCommGroup K]
  (r : H →* G)


instance centralMonoid : Monoid (Central r) where
  one := ⟨1, fun a => by rw [one_mul, mul_one]⟩
  mul x y := ⟨x.val * y.val, fun a => by
    rw [mul_assoc, y.property, ← mul_assoc, x.property, mul_assoc]⟩
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)

/-- Apply the first equivariant map, then the second. -/
def chain (F D : RegularMap r) : RegularMap r where
  obj i := D.obj (F.obj i)
  left a x := by rw [F.left, D.left]
  right x a := by rw [F.right, D.right]

/-- Compose regular bimodule endofunctors, including the module compositor. -/
def composeEnd (F D : BimoduleEnd r K) : BimoduleEnd r K where
  label := chain r F.label D.label
  cell i j k a b := F.cell i j k a b +
    D.cell (F.label.obj i) (F.label.obj j) (F.label.obj k) a b
  left _ _ _ := by rw [F.left, D.left, zero_add]
  right _ _ _ := by rw [F.right, D.right, zero_add]
  pentagon i j k l a b c := by
    linear_combination (norm := abel) F.pentagon i j k l a b c +
      D.pentagon (F.label.obj i) (F.label.obj j) (F.label.obj k) (F.label.obj l) a b c

/-- Multiplication becomes composition on the regular module. -/
theorem toEnd_product (X Y : Relative r K) :
    (toEnd r).obj (product X Y) = composeEnd r ((toEnd r).obj X) ((toEnd r).obj Y) := by
  apply Twist.ext
  · apply RegularMap.ext
    funext i
    exact (mul_assoc i X.label.val Y.label.val).symm
  · rfl

variable {F D T U : BimoduleEnd r K}

/-- Horizontal composition of two module transformations. -/
def composeMap (f : F ⟶ D) (g : T ⟶ U) : composeEnd r F T ⟶ composeEnd r D U where
  point := congrArg₂ (chain r) f.point g.point
  cmp i j a := f.cmp i j a + g.cmp (F.label.obj i) (F.label.obj j) a
  unit i := by rw [f.unit, g.unit, zero_add]
  square i j k a b := by
    dsimp [composeEnd]
    rw [← f.point]
    linear_combination (norm := abel) f.square i j k a b +
      g.square (F.label.obj i) (F.label.obj j) (F.label.obj k) a b

/-- Horizontal composition on modifications. -/
def composeChange {f h : F ⟶ D} {g k : T ⟶ U} (s : f ⟶ h) (t : g ⟶ k) :
    composeMap r f g ⟶ composeMap r h k :=
  ⟨fun i => s.app i + t.app (F.label.obj i), fun i j a => by
    dsimp [composeMap]
    linear_combination (norm := abel) s.natural i j a +
      t.natural (F.label.obj i) (F.label.obj j) a⟩

/-- Composition, with its interchange constraints, on the full 2-category. -/
def endTensor : BimoduleEnd r K × BimoduleEnd r K ⥤ᵖ BimoduleEnd r K where
  obj x := composeEnd r x.1 x.2
  map f := composeMap r f.1 f.2
  map₂ s := composeChange r s.1 s.2
  map₂_id _ := Change.ext (funext fun _ => zero_add _)
  map₂_comp {a b} _ _ _ s t := Change.ext (funext fun i =>
    add_add_add_comm (s.1.app i) (t.1.app i) (s.2.app (a.1.label.obj i)) (t.2.app (a.1.label.obj i)))
  mapId _ := Change.zeroIso (Gauge.ext (by funext; exact zero_add _))
  mapComp {a b c} f g := Change.zeroIso (Gauge.ext (by
    funext i j u
    change f.1.cmp i j u + g.1.cmp i j u +
      (f.2.cmp (a.1.label.obj i) (a.1.label.obj j) u + g.2.cmp (a.1.label.obj i) (a.1.label.obj j) u) =
      f.1.cmp i j u + f.2.cmp (a.1.label.obj i) (a.1.label.obj j) u +
      (g.1.cmp i j u + g.2.cmp (b.1.label.obj i) (b.1.label.obj j) u)
    rw [f.1.point]
    abel))
  map₂_whisker_left {a b c} f _ _ s := Change.ext (funext fun i => by
    change s.1.app i + s.2.app (a.1.label.obj i) = 0 + (s.1.app i + s.2.app (b.1.label.obj i) + 0)
    rw [f.1.point, add_zero, zero_add])
  map₂_whisker_right {a b c} _ _ s _ := Change.ext (funext fun i =>
    show s.1.app i + s.2.app (a.1.label.obj i) = 0 + (s.1.app i + s.2.app (a.1.label.obj i) + 0) by simp)
  map₂_associator _ _ _ := Change.ext (funext fun _ =>
    show (0 : K) + 0 = 0 + (0 + (0 + (0 + 0))) by simp)
  map₂_left_unitor _ := Change.ext (funext fun _ => show (0 : K) + 0 = 0 + (0 + 0) by simp)
  map₂_right_unitor _ := Change.ext (funext fun _ => show (0 : K) + 0 = 0 + (0 + 0) by simp)

private theorem end_identity {f g : F ⟶ D} (e : f = g) :
    Gray.IsIdentity (Change.zeroIso e) := ⟨e, Change.zeroIso_eq e⟩

/-- The regular endomorphism Gray monoid. -/
def endGray : Gray.MonoidStructure (BimoduleEnd r K) where
  unit := ⟨⟨id, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ _ => 0,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  tensor := endTensor r
  cubical := {
    normal := fun _ => by simp only [endTensor]; apply end_identity
    fst := fun _ _ _ => by simp only [endTensor]; apply end_identity
    snd := fun _ _ _ => by simp only [endTensor]; apply end_identity }
  assoc := twist_ext
    (fun x => by
      apply Twist.ext
      · rfl
      · funext; exact add_assoc _ _ _)
    (fun _ => by funext; exact add_assoc _ _ _)
    (fun _ => funext fun _ => add_assoc _ _ _)
    (fun _ => funext fun _ => show (0 : K) + 0 + 0 + 0 + 0 = (0 + 0 + (0 + 0 + 0 + 0)) + 0 by simp)
    (fun _ _ => funext fun _ => show (0 : K) + 0 + 0 + 0 + 0 = (0 + 0 + (0 + 0 + 0 + 0)) + 0 by simp)
  left := twist_ext
    (fun _ => by
      apply Twist.ext
      · rfl
      · funext; exact zero_add _)
    (fun _ => by funext; exact zero_add _)
    (fun _ => funext fun _ => zero_add _)
    (fun _ => funext fun _ => show (0 : K) + 0 + 0 = 0 by simp)
    (fun _ _ => funext fun _ => show (0 : K) + 0 + 0 = 0 by simp)
  right := twist_ext
    (fun _ => by
      apply Twist.ext
      · rfl
      · funext; exact add_zero _)
    (fun _ => by funext; exact add_zero _)
    (fun _ => funext fun _ => add_zero _)
    (fun _ => funext fun _ => show (0 : K) + 0 + 0 = 0 by simp)
    (fun _ _ => funext fun _ => show (0 : K) + 0 + 0 = 0 by simp)


/-- Unit preservation for extension of a half-braiding. -/
theorem toEnd_unit : (toEnd (K := K) r).obj gray.unit = (endGray r).unit := by
  apply Twist.ext
  · apply RegularMap.ext
    funext x
    exact mul_one x
  · rfl

/-- Tensor preservation on objects, arrows, modifications and pseudofunctor constraints. -/
theorem toEnd_tensor :
    tensor.comp (toEnd (K := K) r) =
    (Gray.pair ((fst _ _).toPseudofunctor.comp (toEnd r))
      ((snd _ _).toPseudofunctor.comp (toEnd r))).comp (endTensor r) := by
  apply twist_ext
  · exact fun x => toEnd_product r x.1 x.2
  · intros; rfl
  · intros; rfl
  · intro; funext; change (0 : K) + 0 = (0 + 0 + (0 + 0)) + 0; simp
  · intros; funext; change (0 : K) + 0 = (0 + 0 + (0 + 0)) + 0; simp

end CatLib.TwoCategory.HigherCenter
