/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:24:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OddLine
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Coherence of an odd line

The sign of the self-braiding forces any trivialization of the square
of an odd line to be associative. Thus the tensor product of two
homogeneous lines is their parity sum with its usual Koszul symmetry.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace OddLine
open BraidedCategory Preadditive

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The even and odd homogeneous lines. -/
def line (L : C) (a : Bool) : C := if a then L else 𝟙_ C

variable [SymmetricCategory C] [Preadditive C] [MonoidalPreadditive C]
  {L : C} (u : OddLine L)

omit [MonoidalPreadditive C] in
include u in
theorem invertible (a : Bool) : IsTensorInvertible (line L a) := by
  cases a
  · exact isTensorInvertible_unit
  · exact ⟨L, ⟨u.square⟩, ⟨u.square⟩⟩

/-- The multiplication table of the two parities. -/
def mulIso : ∀ a b, line L a ⊗ line L b ≅ line L (a ^^ b)
  | false, false => λ_ _
  | false, true => λ_ _
  | true, false => ρ_ _
  | true, true => u.square

/-- On three odd factors the two signs in the hexagon cancel. -/
theorem square_assoc :
    u.square.hom ▷ L ≫ (λ_ L).hom =
    (α_ L L L).hom ≫ L ◁ u.square.hom ≫ (ρ_ L).hom := by
  have e := braiding_naturality_left_assoc u.square.hom L (ρ_ L).hom
  rw [braiding_rightUnitor, braiding_tensor_left_hom, u.sign] at e
  have l : L ◁ (-𝟙 (L ⊗ L)) = -(L ◁ 𝟙 _) := (tensorLeft L).map_neg
  have r : (-𝟙 (L ⊗ L)) ▷ L = -(𝟙 _ ▷ L) := (tensorRight L).map_neg
  simpa [l,r] using e

/-- The comultiplication form of associativity, for acting on
homogeneous vectors by tensor product. -/
theorem mulIso_assoc (a b c : Bool) :
    (u.mulIso (a ^^ b) c).inv ≫ (u.mulIso a b).inv ▷ line L c ≫
      (α_ (line L a) (line L b) (line L c)).hom =
    eqToHom (congrArg (line L) (Bool.xor_assoc a b c)) ≫
      (u.mulIso a (b ^^ c)).inv ≫ line L a ◁ (u.mulIso b c).inv := by
  have h : (λ_ L).inv ≫ u.square.inv ▷ L ≫ (α_ L L L).hom =
      (ρ_ L).inv ≫ L ◁ u.square.inv := by
    apply (cancel_epi (u.square.hom ▷ L ≫ (λ_ L).hom)).mp
    conv => rhs; lhs; rw [u.square_assoc]
    simp [← whiskerLeft_comp]
  cases a <;> cases b <;> cases c <;>
    simp only [line, mulIso, eqToHom_refl, Category.id_comp] <;> try solve | monoidal
  · change (ρ_ L).inv ≫ (λ_ L).inv ▷ _ ≫ _ = (λ_ L).inv ≫ _ ◁ (ρ_ L).inv
    monoidal
  · change u.square.inv ≫ (λ_ L).inv ▷ _ ≫ _ =
      (λ_ (𝟙_ C)).inv ≫ _ ◁ u.square.inv
    simp
  · change (λ_ (𝟙_ C)).inv ≫ u.square.inv ▷ _ ≫ _ =
      u.square.inv ≫ _ ◁ (ρ_ L).inv
    simp [unitors_inv_equal]
  · exact h

omit [MonoidalPreadditive C] in
/-- The braiding on homogeneous vectors in degree one contributes one sign. -/
theorem mulIso_braiding (a b : Bool) :
    (u.mulIso a b).inv ≫ (β_ (line L a) (line L b)).hom =
      if a && b then -(eqToHom (congrArg (line L) (Bool.xor_comm a b)) ≫ (u.mulIso b a).inv)
      else eqToHom (congrArg (line L) (Bool.xor_comm a b)) ≫ (u.mulIso b a).inv := by
  cases a <;> cases b <;>
    simp [line, mulIso, u.sign, braiding_tensorUnit_left, braiding_tensorUnit_right,
      unitors_inv_equal]

end OddLine
end CatLib
