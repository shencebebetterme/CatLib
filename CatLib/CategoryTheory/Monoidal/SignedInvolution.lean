/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:58:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Involutions
public import CatLib.CategoryTheory.Monoidal.OddLine
public import CatLib.TensorCategory.Tannaka.Koszul

/-! # Adjoining the odd line

Objects with involution, equipped with the Koszul braiding, contain both
the original category with trivial involution and the self-dual odd line.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace Involutions
open Preadditive BraidedCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The nontrivial arrow acts by a monoidal parity operator. -/
def parity : Parity (B ⥤ C) where
  app X :=
    { app := fun _ => X.map (show star ⟶ star from (-1 : ℤˣ))
      naturality := by
        intro a b f
        cases a
        cases b
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg X.map (mul_comm (-1 : ℤˣ) f) }
  natural f := by
    ext x
    cases x
    exact (f.naturality (show star ⟶ star from (-1 : ℤˣ))).symm
  square X := by
    ext x
    cases x
    change X.map _ ≫ X.map _ = 𝟙 _
    rw [← X.map_comp]
    exact X.map_id _
  tensor _ _ := rfl

variable [Preadditive C] [MonoidalPreadditive C]

/-- The sign representation on the tensor unit. -/
def odd : B ⥤ C where
  obj _ := 𝟙_ C
  map f := if @Eq ℤˣ f 1 then 𝟙 _ else -𝟙 _
  map_id _ := rfl
  map_comp f g := by
    change ℤˣ at f g
    change (if g * f = 1 then 𝟙 _ else -𝟙 _) = _
    rcases Int.units_eq_one_or f with rfl | rfl <;>
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp

theorem neg_tensor_neg (X Y : C) : (-𝟙 X) ⊗ₘ (-𝟙 Y) = 𝟙 _ := by
  have r : (-𝟙 X) ▷ Y = -(𝟙 X ▷ Y) := (tensorRight Y).map_neg
  have l : X ◁ (-𝟙 Y) = -(X ◁ 𝟙 Y) := (tensorLeft X).map_neg
  rw [tensorHom_def, r, l, id_whiskerRight, whiskerLeft_id, neg_comp, comp_neg,
    Category.id_comp, neg_neg]

/-- The square of the sign representation carries trivial involution. -/
def oddSquare : odd C ⊗ odd C ≅ 𝟙_ (B ⥤ C) :=
  NatIso.ofComponents (fun _ => ρ_ (𝟙_ C)) (by
    intro a b f
    change ℤˣ at f
    rcases Int.units_eq_one_or f with rfl | rfl <;> simp [odd, neg_tensor_neg])

/-- The unit self-duality gives a duality between two copies of the odd line. -/
scoped instance dual : HasRightDual (odd C) where
  rightDual := odd C
  exact := {
    evaluation' := (oddSquare C).hom
    coevaluation' := (oddSquare C).inv
    coevaluation_evaluation' := by
      ext x
      exact ExactPairing.coevaluation_evaluation (𝟙_ C) (𝟙_ C)
    evaluation_coevaluation' := by
      ext x
      exact ExactPairing.evaluation_coevaluation (𝟙_ C) (𝟙_ C)
  }

variable (k : Type w) [Field k] [NeZero (2 : k)] [Linear k C] [MonoidalLinear k C]
    [SymmetricCategory C]

/-- The Koszul modification of the crossing on two odd lines is minus identity. -/
def oddLine : letI := (parity C).koszul k; OddLine (odd C) := by
  have b : (β_ (odd C) (odd C)).hom = 𝟙 _ := by
    ext x
    change (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _
    apply (cancel_mono (λ_ (𝟙_ C)).hom).mp
    rw [braiding_leftUnitor, Category.id_comp, unitors_equal]
  have p : (parity C).app (odd C) = -𝟙 _ := by
    ext x
    cases x
    rfl
  have e : Parity.even k (-𝟙 (odd C)) = 0 := by simp [Parity.even]
  have o : Parity.odd k (-𝟙 (odd C)) = 𝟙 _ := by
    rw [Parity.odd, sub_neg_eq_add, ← two_smul k, inv_smul_smul₀ (NeZero.ne (2 : k))]
  have h : (parity C).cross k (odd C) (odd C) = -𝟙 _ := by
    rw [Parity.cross, b, Category.comp_id, Parity.sign, p, e, o,
      MonoidalPreadditive.zero_tensor, zero_add, id_tensorHom]
    exact ((tensorLeft (odd C)).map_neg (f := 𝟙 (odd C))).trans (by simp)
  letI := (parity C).koszul k
  exact ⟨oddSquare C,h⟩

/-- On objects with trivial involution, the Koszul modification does nothing. -/
@[instance_reducible] def braided_const :
    letI := ((parity C).koszul k).toBraidedCategory
    (Functor.const B : C ⥤ B ⥤ C).Braided := by
  have trivial (X Y : C) :
      (parity C).cross k ((Functor.const B).obj X) ((Functor.const B).obj Y) =
        (β_ ((Functor.const B).obj X) ((Functor.const B).obj Y)).hom := by
    let A := (Functor.const B).obj X
    have p : (parity C).app A = 𝟙 _ := rfl
    have e : Parity.even k (𝟙 A) = 𝟙 _ := by
      rw [Parity.even, ← two_smul k, inv_smul_smul₀ (NeZero.ne (2 : k))]
    have o : Parity.odd k (𝟙 A) = 0 := by simp [Parity.odd]
    rw [Parity.cross, Parity.sign, p, e, o, MonoidalPreadditive.zero_tensor, add_zero,
      id_tensorHom, whiskerLeft_id, Category.id_comp]
  letI := ((parity C).koszul k).toBraidedCategory
  refine { braided := ?_ }
  intro X Y
  change _ = (parity C).cross k ((Functor.const B).obj X) ((Functor.const B).obj Y) ≫ _
  rw [trivial]
  ext x
  change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
  simp

end Involutions
end CatLib
