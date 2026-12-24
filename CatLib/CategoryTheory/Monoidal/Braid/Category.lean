/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:40:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.BlockNaturality
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-! # The strict tensor category of braids

The objects are the strand counts. There are no arrows between different
counts, and the automorphisms at `n` are the presented Artin group.
Juxtaposition is the tensor product. See Joyal–Street, *Braided tensor categories*.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- An object of the braid category. -/
@[ext] structure Braid where
  size : ℕ

namespace Braid
variable {W X Y Z : Braid}

/-- The only arrows are braids at a single strand count. -/
inductive Hom : Braid → Braid → Type
  | of (X : Braid) (g : GroupOn X.size) : Hom X X

instance : SmallCategory Braid where
  Hom := Hom
  id X := .of X 1
  comp f g := by
    cases f with | of a =>
    cases g with | of b =>
    exact .of _ (b * a)
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [mul_assoc]

/-- The braid represented by an arrow, read at its source. -/
def artin : {X Y : Braid} → (X ⟶ Y) → GroupOn X.size
  | _, _, .of _ g => g

theorem eq_of_hom (f : X ⟶ Y) : X = Y := by cases f; rfl

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : artin f = artin g) : f = g := by
  cases f
  cases g
  exact congrArg (Hom.of _) h

/-- Extend the arrow by stationary strands on both sides. -/
def placed (N i : ℕ) (f : X ⟶ Y) := ArtinBraid.insert N i X.size (artin f)

theorem ext_placed {f g : X ⟶ Y}
    (h : ∀ N i, i + X.size ≤ N → placed N i f = placed N i g) : f = g :=
  hom_ext (by simpa only [placed, insert_zero] using h X.size 0 (by omega))

theorem placed_comp (N i : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    placed N i (f ≫ g) = placed N i g * placed N i f := by
  cases f
  cases g
  exact map_mul (ArtinBraid.insert N i _) _ _

theorem placed_id (N i : ℕ) (X : Braid) : placed N i (𝟙 X) = 1 := map_one _

theorem placed_eqToHom (N i : ℕ) (h : X = Y) : placed N i (eqToHom h) = 1 := by
  cases h
  exact placed_id N i _

/-- A braid as an automorphism. -/
def iso (X : Braid) (g : GroupOn X.size) : X ≅ X where
  hom := .of X g
  inv := .of X g⁻¹
  hom_inv_id := congrArg (Hom.of _) (inv_mul_cancel g)
  inv_hom_id := congrArg (Hom.of _) (mul_inv_cancel g)

instance (f : X ⟶ Y) : IsIso f := by
  cases f with
  | of g => exact (iso _ g).isIso_hom

/-- No quotient beyond the two sets of Artin relations. -/
def autEquiv (X : Braid) : GroupOn X.size ≃* Aut X where
  toFun g := .of (iso X g)
  invFun e := artin e.asIso.hom
  left_inv _ := rfl
  right_inv _ := Aut.ext (Iso.ext (hom_ext rfl))
  map_mul' _ _ := Aut.ext (Iso.ext rfl)

def tensor (X Y : Braid) : Braid := ⟨X.size + Y.size⟩

def tensorHom : {W X Y Z : Braid} → (W ⟶ X) → (Y ⟶ Z) → (tensor W Y ⟶ tensor X Z)
  | _, _, _, _, .of _ a, .of _ b => .of _ (juxtapose a b)

instance tensorStruct : MonoidalCategoryStruct Braid where
  tensorObj := tensor
  tensorUnit := ⟨0⟩
  tensorHom := tensorHom
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f X := tensorHom f (𝟙 X)
  associator _ _ _ := eqToIso (Braid.ext (Nat.add_assoc _ _ _))
  leftUnitor _ := eqToIso (Braid.ext (Nat.zero_add _))
  rightUnitor _ := eqToIso rfl

@[simp] theorem size_tensor (X Y : Braid) : (X ⊗ Y).size = X.size + Y.size := rfl
@[simp] theorem size_unit : (𝟙_ Braid).size = 0 := rfl

theorem placed_tensor (N i : ℕ) (f : W ⟶ X) (g : Y ⟶ Z) (h : i + (W.size + Y.size) ≤ N) :
    placed N i (f ⊗ₘ g) = placed N (i + Y.size) f * placed N i g := by
  cases f
  cases g
  exact insert_juxtapose h _ _

theorem placed_assoc (N i : ℕ) (X Y Z : Braid) :
    placed N i (α_ X Y Z).hom = 1 := placed_eqToHom _ _ (by ext; simp [Nat.add_assoc])
theorem placed_assoc_inv (N i : ℕ) (X Y Z : Braid) :
    placed N i (α_ X Y Z).inv = 1 := placed_eqToHom _ _ (by ext; simp [Nat.add_assoc])
theorem placed_left (N i : ℕ) (X : Braid) :
    placed N i (λ_ X).hom = 1 := placed_eqToHom _ _ (by ext; simp)
theorem placed_right (N i : ℕ) (X : Braid) :
    placed N i (ρ_ X).hom = 1 := placed_eqToHom _ _ (by ext; simp)

instance monoidal : MonoidalCategory Braid := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := by
    intro X Y
    apply hom_ext
    change juxtapose (1 : GroupOn X.size) (1 : GroupOn Y.size) = 1
    simp [juxtapose])
  (id_tensorHom := by intros; rfl)
  (tensorHom_id := by intros; rfl)
  (tensorHom_comp_tensorHom := by
    intro A B D E F G a b c d
    cases a; cases b; cases c; cases d
    exact congrArg (Hom.of _) (juxtapose_mul _ _ _ _).symm)
  (associator_naturality := by
    intro _ _ _ _ _ _ f g h
    cases f; cases g; cases h
    apply ext_placed; intro N i hi
    simp only [size_tensor] at hi
    simp (disch := (try simp only [size_tensor]); omega) only [placed_comp, placed_assoc, placed_tensor,
      one_mul, mul_one, mul_assoc, size_tensor, Nat.add_comm, Nat.add_left_comm])
  (leftUnitor_naturality := by
    intro _ _ f; cases f
    apply ext_placed; intro N i hi
    simp only [size_tensor, size_unit] at hi
    simp (disch := (try simp only [size_tensor, size_unit]); omega) only [placed_comp, placed_id, placed_left,
      placed_tensor, one_mul, mul_one])
  (rightUnitor_naturality := by
    intro _ _ f; cases f
    apply ext_placed; intro N i hi
    simp only [size_tensor, size_unit] at hi
    simp (disch := (try simp only [size_tensor, size_unit]); omega) only [placed_comp, placed_id, placed_right,
      placed_tensor, one_mul, mul_one, size_unit, Nat.add_zero])
  (pentagon := by
    intro W X Y Z
    apply ext_placed; intro N i hi
    simp only [size_tensor] at hi
    simp (disch := (try simp only [size_tensor]); omega) only [placed_comp, placed_assoc, placed_id,
      placed_tensor, mul_one])
  (triangle := by
    intro X Y
    apply ext_placed; intro N i hi
    simp only [size_tensor, size_unit] at hi
    simp (disch := (try simp only [size_tensor, size_unit]); omega) only [placed_comp, placed_assoc,
      placed_id, placed_left, placed_right, placed_tensor, mul_one])

instance strict : Bicategory.Strict (MonoidalSingleObj Braid) where
  id_comp := fun _ => Braid.ext (Nat.zero_add _)
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => Braid.ext (Nat.add_assoc _ _ _)
  leftUnitor_eqToIso := fun _ => rfl
  rightUnitor_eqToIso := fun _ => rfl
  associator_eqToIso := fun _ _ _ => rfl

end Braid
end CatLib
