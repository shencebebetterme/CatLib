/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:48:24 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Comparison
public import Mathlib.CategoryTheory.Bicategory.End

/-! # The center of the endomorphism corner

For an ordered algebra `S` with carrier `a`, an endobimodule is an
element `x` of the corner `aPa`, characterized by `a * x = x = x * a`.
We use the diagrammatic product `x ≫ y` with value `y.val * x.val`.

The center of this corner agrees with the monotone endomorphisms of
the regular corner bimodule that commute with both actions. Evaluation
at the diagonal and translation are inverse, including on the orders
and the multiplications. This is the ordered regular-bimodule
description of the center, compare EGNO §7.13.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}

/-- Composition in the ordered Morita bicategory is relative product. -/
theorem comp_val (x : S ⟶ T) (y : T ⟶ U) : (x ≫ y).val = y.val * x.val := rfl

theorem comp_assoc (x : S ⟶ T) (y : T ⟶ U) (z : U ⟶ V) :
    (x ≫ y) ≫ z = x ≫ y ≫ z := relative_assoc x y z

@[simp] theorem id_comp (x : S ⟶ T) : 𝟙 S ≫ x = x := relative_left x
@[simp] theorem comp_id (x : S ⟶ T) : x ≫ 𝟙 T = x := relative_right x

theorem comp_mono {x x' : S ⟶ T} {y y' : T ⟶ U} (h : x ≤ x') (k : y ≤ y') :
    x ≫ y ≤ x' ≫ y' := relative_mono h k

/-- The ordered center of `aPa`. Its elements commute with every
endobimodule under relative product. -/
def cornerCenter (S : Alg P) := {z : S ⟶ S // ∀ x : S ⟶ S, z ≫ x = x ≫ z}

instance (S : Alg P) : PartialOrder S.cornerCenter :=
  inferInstanceAs (PartialOrder {z : S ⟶ S // ∀ x : S ⟶ S, z ≫ x = x ≫ z})

namespace cornerCenter

/-- Read an element of the center as an ordinary central element of the corner. -/
theorem commutes (z : S.cornerCenter) (x : P) (hl : S.obj * x = x) (hr : x * S.obj = x) :
    z.val.val * x = x * z.val.val :=
  congrArg Subtype.val (z.property ⟨x, hl, hr⟩).symm

/-- A central element of the corner defines a central endobimodule. -/
def ofCorner (z : P) (hl : S.obj * z = z) (hr : z * S.obj = z)
    (h : ∀ x : P, S.obj * x = x → x * S.obj = x → z * x = x * z) :
    S.cornerCenter :=
  ⟨⟨z, hl, hr⟩, fun x => Subtype.ext (h x.val x.property.1 x.property.2).symm⟩

instance : One S.cornerCenter := ⟨⟨𝟙 S, fun x => by rw [id_comp, comp_id]⟩⟩

instance : Mul S.cornerCenter where
  mul z w := ⟨z.val ≫ w.val, fun x => by
    rw [comp_assoc, w.property x, ← comp_assoc, z.property x, comp_assoc]⟩

@[simp] theorem one_val : (1 : S.cornerCenter).val = 𝟙 S := rfl
@[simp] theorem mul_val (z w : S.cornerCenter) : (z * w).val = z.val ≫ w.val := rfl

instance : CommMonoid S.cornerCenter where
  one_mul z := Subtype.ext (id_comp z.val)
  mul_one z := Subtype.ext (comp_id z.val)
  mul_assoc z w r := Subtype.ext (comp_assoc z.val w.val r.val)
  mul_comm z w := Subtype.ext (z.property w.val)

instance : MulLeftMono S.cornerCenter where
  elim z _ _ h := comp_mono (le_refl z.val) h

instance : MulRightMono S.cornerCenter where
  elim z _ _ h := comp_mono h (le_refl z.val)

end cornerCenter

/-- Endomorphisms of the regular corner bimodule, ordered pointwise.
The two equations encode right and left equivariance. -/
def regularEnd (S : Alg P) :=
  {F : (S ⟶ S) →o (S ⟶ S) // ∀ x y, F (x ≫ y) = F x ≫ y ∧ F (x ≫ y) = x ≫ F y}

instance (S : Alg P) : PartialOrder S.regularEnd :=
  inferInstanceAs (PartialOrder
    {F : (S ⟶ S) →o (S ⟶ S) // ∀ x y, F (x ≫ y) = F x ≫ y ∧ F (x ≫ y) = x ≫ F y})

/-- Translation by a central element is equivariant on both sides. -/
def translate (z : S.cornerCenter) : S.regularEnd where
  val := ⟨fun x => x ≫ z.val, fun _ _ h => comp_mono h le_rfl⟩
  property x y := by
    change ((x ≫ y) ≫ z.val = (x ≫ z.val) ≫ y) ∧ ((x ≫ y) ≫ z.val = x ≫ y ≫ z.val)
    rw [comp_assoc, comp_assoc, z.property y]
    exact ⟨rfl, rfl⟩

/-- Evaluation at the diagonal lands in the center by the two equivariance laws. -/
def atDiagonal (F : S.regularEnd) : S.cornerCenter where
  val := F.val (𝟙 S)
  property x := by
    rw [← (F.property (𝟙 S) x).1, ← (F.property x (𝟙 S)).2, id_comp, comp_id]

@[simp] theorem atDiagonal_translate (z : S.cornerCenter) : atDiagonal (translate z) = z :=
  Subtype.ext (id_comp z.val)

@[simp] theorem translate_atDiagonal (F : S.regularEnd) : translate (atDiagonal F) = F := by
  apply Subtype.ext
  apply OrderHom.ext
  funext x
  exact (F.property x (𝟙 S)).2.symm.trans (congrArg F.val (comp_id x))

/-- The center as the actual ordered category of two-sided equivariant
endomorphisms. Inverse on objects is evaluation at the diagonal. -/
def regularOrderIso (S : Alg P) : S.cornerCenter ≃o S.regularEnd where
  toFun := translate
  invFun := atDiagonal
  left_inv := atDiagonal_translate
  right_inv := translate_atDiagonal
  map_rel_iff' := by
    intro z w
    refine ⟨fun h => ?_, fun h x => comp_mono (le_refl x) h⟩
    have e : atDiagonal (translate z) ≤ atDiagonal (translate w) := h (𝟙 S)
    simpa only [atDiagonal_translate] using e

namespace regularEnd

instance : One S.regularEnd := ⟨⟨OrderHom.id, fun _ _ => ⟨rfl, rfl⟩⟩⟩

/-- Multiplication is composition in diagrammatic order. -/
instance : Mul S.regularEnd where
  mul F G := ⟨G.val.comp F.val, fun x y => by
    change G.val (F.val (x ≫ y)) = G.val (F.val x) ≫ y ∧
      G.val (F.val (x ≫ y)) = x ≫ G.val (F.val y)
    exact ⟨(congrArg G.val (F.property x y).1).trans (G.property (F.val x) y).1,
      (congrArg G.val (F.property x y).2).trans (G.property x (F.val y)).2⟩⟩

@[simp] theorem one_apply (x : S ⟶ S) : (1 : S.regularEnd).val x = x := rfl
@[simp] theorem mul_apply (F G : S.regularEnd) (x : S ⟶ S) :
    (F * G).val x = G.val (F.val x) := rfl

end regularEnd

@[simp] theorem translate_one : translate (1 : S.cornerCenter) = 1 :=
  Subtype.ext (OrderHom.ext _ _ (funext fun x => comp_id x))

@[simp] theorem translate_mul (z w : S.cornerCenter) :
    translate (z * w) = translate z * translate w :=
  Subtype.ext (OrderHom.ext _ _ (funext fun x => (comp_assoc x z.val w.val).symm))

namespace regularEnd

instance : CommMonoid S.regularEnd where
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  mul_comm F G := by
    rw [← translate_atDiagonal F, ← translate_atDiagonal G, ← translate_mul, ← translate_mul,
      mul_comm]

instance : MulLeftMono S.regularEnd where
  elim F _ _ h x := h (F.val x)

instance : MulRightMono S.regularEnd where
  elim G _ _ h x := G.val.monotone (h x)

end regularEnd

end CatLib.TwoCategory.Gray.Ordered.Alg
