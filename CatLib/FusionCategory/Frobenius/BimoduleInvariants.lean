/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:57:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceExact
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The two invariant actions on an internal bimodule

For a braided commutative algebra B, every invariant element acts by
a bimodule endomorphism on either side. The actions commute with one
another and with all morphisms. Their images in the trace quotient
agree even when the two endomorphisms are different.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Invariant
open CategoryTheory MonoidalCategory BraidedCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    (M : Bimod (Mon.mk B) (Mon.mk B))
local notation "Reg" => Bimod.regular (Mon.mk B)
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)
local notation "R" => (𝟙_ C ⟶ B)

def left (a : R) : M.X ⟶ M.X := (λ_ M.X).inv ≫ a ▷ M.X ≫ M.actLeft
def right (a : R) : M.X ⟶ M.X := (ρ_ M.X).inv ≫ M.X ◁ a ≫ M.actRight

theorem left_one : left B M η[B] = 𝟙 _ := by
  rw [left, M.one_actLeft, Iso.inv_hom_id]

theorem right_one : right B M η[B] = 𝟙 _ := by
  rw [right, M.actRight_one, Iso.inv_hom_id]

theorem left_mul (a b : R) : left B M (invMul B a b) = left B M b ≫ left B M a := by
  unfold left invMul pair
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, M.left_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]
  monoidal

theorem right_mul (a b : R) : right B M (invMul B a b) = right B M a ≫ right B M b := by
  unfold right invMul pair
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, M.right_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc]
  monoidal

theorem left_actRight (a : R) :
    M.actRight ≫ left B M a = left B M a ▷ B ≫ M.actRight := by
  rw [left, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, comp_whiskerRight,
    comp_whiskerRight, Category.assoc, Category.assoc, M.middle_assoc]
  monoidal

theorem right_actLeft (a : R) :
    M.actLeft ≫ right B M a = B ◁ right B M a ≫ M.actLeft := by
  rw [right, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, whiskerLeft_comp,
    whiskerLeft_comp, Category.assoc, Category.assoc, M.middle_assoc]
  monoidal

theorem left_right (a b : R) : left B M a ≫ right B M b = right B M b ≫ left B M a := by
  rw [right, Category.assoc, Category.assoc, left_actRight, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc]

theorem left_natural {P Q : D} (f : P ⟶ Q) (a : R) :
    left B P a ≫ f.hom = f.hom ≫ left B Q a := by
  rw [left, left, Category.assoc, Category.assoc, f.left_act_hom,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]

theorem right_natural {P Q : D} (f : P ⟶ Q) (a : R) :
    right B P a ≫ f.hom = f.hom ≫ right B Q a := by
  rw [right, right, Category.assoc, Category.assoc, f.right_act_hom,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]

variable [BraidedCategory C] [IsCommMonObj B]

theorem regular (a : R) : left B Reg a = right B Reg a := by
  change (λ_ B).inv ≫ a ▷ B ≫ μ[B] = (ρ_ B).inv ≫ B ◁ a ≫ μ[B]
  rw [← IsCommMonObj.mul_comm B, braiding_naturality_left_assoc,
    braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc, IsCommMonObj.mul_comm]

theorem left_linear (a : R) :
    M.actLeft ≫ left B M a = B ◁ left B M a ≫ M.actLeft := by
  calc
    _ = left B Reg a ▷ M.X ≫ M.actLeft := by
      change _ = ((λ_ B).inv ≫ a ▷ B ≫ μ[B]) ▷ M.X ≫ M.actLeft
      rw [left, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        M.left_assoc]
      monoidal
    _ = _ := by
      rw [regular]
      change ((ρ_ B).inv ≫ B ◁ a ≫ μ[B]) ▷ M.X ≫ M.actLeft = _
      rw [left, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        M.left_assoc]
      monoidal

theorem right_linear (a : R) :
    M.actRight ≫ right B M a = right B M a ▷ B ≫ M.actRight := by
  calc
    _ = M.X ◁ right B Reg a ≫ M.actRight := by
      change _ = M.X ◁ ((ρ_ B).inv ≫ B ◁ a ≫ μ[B]) ≫ M.actRight
      rw [right, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        M.right_assoc]
      monoidal
    _ = _ := by
      rw [← regular]
      change M.X ◁ ((λ_ B).inv ≫ a ▷ B ≫ μ[B]) ≫ M.actRight = _
      rw [right, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        M.right_assoc]
      monoidal

/-- Left multiplication is a bimodule endomorphism. -/
def leftEnd (a : R) : M ⟶ M where
  hom := left B M a
  left_act_hom := left_linear B M a
  right_act_hom := left_actRight B M a

/-- Right multiplication is a bimodule endomorphism. -/
def rightEnd (a : R) : M ⟶ M where
  hom := right B M a
  left_act_hom := right_actLeft B M a
  right_act_hom := right_linear B M a

theorem leftEnd_natural {P Q : D} (g : P ⟶ Q) (a : R) :
    leftEnd B P a ≫ g = g ≫ leftEnd B Q a := Bimod.hom_ext _ _ (left_natural B g a)

theorem rightEnd_natural {P Q : D} (g : P ⟶ Q) (a : R) :
    rightEnd B P a ≫ g = g ≫ rightEnd B Q a := Bimod.hom_ext _ _ (right_natural B g a)

omit [BraidedCategory C] [IsCommMonObj B] in
theorem comp_left (a : R) {U : C} (x : U ⟶ M.X) :
    x ≫ left B M a = (λ_ U).inv ≫ (a ⊗ₘ x) ≫ M.actLeft := by
  rw [left, leftUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def', Category.assoc]

omit [BraidedCategory C] [IsCommMonObj B] in
theorem comp_right (a : R) {U : C} (x : U ⟶ M.X) :
    x ≫ right B M a = (ρ_ U).inv ≫ (x ⊗ₘ a) ≫ M.actRight := by
  rw [right, rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def, Category.assoc]

/-- Passing to the trace identifies the two scalar actions as morphisms. -/
theorem trace_eq [Preadditive C] {k : Type*} [Field k] [Linear k C]
    (p : Rotation k C) (a : R) :
    (Rotation.traceFunctor B p).map (leftEnd B M a) =
      (Rotation.traceFunctor B p).map (rightEnd B M a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective
    (LinearMap.range (Rotation.traceRelation B p M.actLeft M.actRight)) y
  change (Submodule.Quotient.mk (x ≫ left B M a) :
    Rotation.traceSpace B p M.actLeft M.actRight) = Submodule.Quotient.mk (x ≫ right B M a)
  rw [comp_left, comp_right, ← unitors_inv_equal, ← Category.assoc, ← Category.assoc]
  exact (Rotation.trace_balance B p M a x).symm

omit [BraidedCategory C] [IsCommMonObj B] in
theorem left_add [Preadditive C] [MonoidalPreadditive C] (a b : R) :
    left B M (a + b) = left B M a + left B M b := by
  rw [left, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  rfl

omit [BraidedCategory C] [IsCommMonObj B] in
theorem right_add [Preadditive C] [MonoidalPreadditive C] (a b : R) :
    right B M (a + b) = right B M a + right B M b := by
  rw [right, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  rfl

omit [BraidedCategory C] [IsCommMonObj B] in
theorem left_smul [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k]
    [Linear k C] [MonoidalLinear k C] (t : k) (a : R) :
    left B M (t • a) = t • left B M a := by
  rw [left, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rfl

omit [BraidedCategory C] [IsCommMonObj B] in
theorem right_smul [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k]
    [Linear k C] [MonoidalLinear k C] (t : k) (a : R) :
    right B M (t • a) = t • right B M a := by
  rw [right, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  rfl

end CatLib.Frobenius.Hochschild.Invariant
