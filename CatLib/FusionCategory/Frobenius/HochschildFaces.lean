/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:03:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Hochschild
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Face identities for invariant Hochschild chains

Keep a left-associated word as a coefficient object. Its left action reaches
the first factor, while the right action multiplies the final pair. This gives
the cyclic face without permuting tensor factors in the category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {M N : C}

/-- Left action extended across an extra final slot. -/
def extend (l : B ⊗ M ⟶ M) : B ⊗ (M ⊗ B) ⟶ M ⊗ B :=
  (α_ B M B).inv ≫ l ▷ B

/-- Right action on a word ending in a copy of the algebra. -/
def right (M : C) : (M ⊗ B) ⊗ B ⟶ M ⊗ B :=
  (α_ M B B).hom ≫ M ◁ μ[B]

theorem right_assoc (M : C) :
    right B (M ⊗ B) ≫ right B M = right B M ▷ B ≫ right B M := by
  have h := congrArg (fun g =>
    (α_ (M ⊗ B) B B).hom ≫ (α_ M B (B ⊗ B)).hom ≫
      M ◁ (α_ B B B).inv ≫ M ◁ g) (MonObj.mul_assoc B).symm
  unfold right
  convert h using 1 <;> monoidal

theorem right_map (u : M ⟶ N) :
    right B M ≫ u ▷ B = u ▷ B ▷ B ≫ right B N := by
  rw [right, right, Category.assoc, whisker_exchange, associator_naturality_left_assoc]

omit [MonObj B] in
theorem extend_map {l : B ⊗ M ⟶ M} {l' : B ⊗ N ⟶ N} {u : M ⟶ N}
    (h : l ≫ u = B ◁ u ≫ l') :
    extend B l ≫ u ▷ B = B ◁ u ▷ B ≫ extend B l' := by
  rw [extend, extend, Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight,
    associator_inv_naturality_middle_assoc]

theorem extend_right (l : B ⊗ M ⟶ M) :
    extend B (extend B l) ≫ right B M = B ◁ right B M ≫ extend B l := by
  have h := congrArg (fun g => (α_ B (M ⊗ B) B).inv ≫ (α_ B M B).inv ▷ B ≫ g)
    (right_map B l).symm
  unfold extend right
  unfold right at h
  convert h using 1 <;> monoidal

theorem extend_mul :
    extend B μ[B] ≫ μ[B] = B ◁ μ[B] ≫ μ[B] := by
  rw [extend, Category.assoc, MonObj.mul_assoc, Iso.inv_hom_id_assoc]

theorem extend_assoc {l : B ⊗ M ⟶ M} (h : μ[B] ▷ M ≫ l = (α_ _ _ _).hom ≫ B ◁ l ≫ l) :
    μ[B] ▷ (M ⊗ B) ≫ extend B l = (α_ _ _ _).hom ≫ B ◁ extend B l ≫ extend B l := by
  have hh := congrArg (fun g => (α_ (B ⊗ B) M B).inv ≫ g ▷ B) h
  unfold extend
  convert hh using 1 <;> monoidal

variable [RightRigidCategory C] (p : PivotalStructure C)

/-- The cyclic face with specified left action on the initial block. -/
def cyclic (l : B ⊗ M ⟶ M) (f : 𝟙_ C ⟶ M ⊗ B) :=
  rotateForm p M B f ≫ l

omit [MonObj B] in
theorem cyclic_map {l : B ⊗ M ⟶ M} {l' : B ⊗ N ⟶ N} {u : M ⟶ N}
    (h : l ≫ u = B ◁ u ≫ l') (f : 𝟙_ C ⟶ M ⊗ B) :
    cyclic B p l f ≫ u = cyclic B p l' (f ≫ u ▷ B) := by
  rw [cyclic, cyclic, rotateForm_natural_first, Category.assoc, h, Category.assoc]

/-- Bringing the final two entries to the front successively has the same effect
as multiplying them first and then rotating. -/
theorem cyclic_cyclic {l : B ⊗ M ⟶ M} (h : μ[B] ▷ M ≫ l = (α_ _ _ _).hom ≫ B ◁ l ≫ l)
    (f : 𝟙_ C ⟶ (M ⊗ B) ⊗ B) :
    cyclic B p l (cyclic B p (extend B l) f) = cyclic B p l (f ≫ right B M) := by
  have hr := rotateForm_tensor p B M B (rotateForm p (M ⊗ B) B f)
  rw [rotate_twice] at hr
  unfold cyclic extend right
  rw [← Category.assoc, rotateForm_natural_first, ← hr, ← Category.assoc f,
    rotateForm_natural_rest]
  simp only [Category.assoc, h]

end CatLib.Frobenius.Hochschild
