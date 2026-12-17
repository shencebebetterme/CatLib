/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:49:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Coinvariants
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Total-degree multiplication on the braid coinvariants of §2

First append a word, then descend along its quotient. The defining rules for
appending one factor prove the graded algebra laws by induction.
-/

@[expose] public section
noncomputable section

namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory Limits ArtinBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    (X : C) [RigidCategory C]

/-- Append a word before taking the quotient in its degree. -/
def appendWord (n : ℕ) : (m : ℕ) → obj X n ⊗ word X m ⟶ obj X (n + m)
  | 0 => (ρ_ _).hom
  | m + 1 => (α_ _ _ X).inv ≫ appendWord n m ▷ X ≫ append X (n + m)

instance epi_appendWord (n m : ℕ) : Epi (appendWord X n m) := by
  let := Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction X (Xᘁ))
  induction m with
  | zero => rw [appendWord]; infer_instance
  | succ m ih =>
    rw [appendWord]
    have : Epi (appendWord X n m ▷ X) := (tensorRight X).map_epi (appendWord X n m)
    infer_instance

omit [Abelian C] [RigidCategory C] in
private theorem lastCrossing_append {A B D : C} (f : A ⊗ B ⟶ D) :
    A ◁ (lastCrossing X B).hom ≫ (α_ A (B ⊗ X) X).inv ≫
      (α_ A B X).inv ▷ X ≫ f ▷ X ▷ X =
    (α_ A (B ⊗ X) X).inv ≫ (α_ A B X).inv ▷ X ≫ f ▷ X ▷ X ≫
      (lastCrossing X D).hom := by
  have hf : f ▷ X ▷ X ≫ (lastCrossing X D).hom =
      (lastCrossing X (A ⊗ B)).hom ≫ f ▷ X ▷ X := lastCrossing_natural X f
  rw [hf]
  simp only [lastCrossing, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  monoidal

theorem crossing_appendWord (n m i : ℕ) (hi : i + 1 < m) :
    obj X n ◁ (crossing X (𝟙_ C) m i).hom ≫ appendWord X n m = appendWord X n m := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      cases m with
      | zero => omega
      | succ m =>
        change obj X n ◁ (lastCrossing X (word X m)).hom ≫ _ = _
        rw [appendWord, appendWord]
        simp only [comp_whiskerRight, Category.assoc]
        erw [reassoc_of% (lastCrossing_append X (appendWord X n m)), append_append_braiding]
        rfl
    | succ i =>
      change obj X n ◁ (crossing X (𝟙_ C) m i).hom ▷ X ≫ _ = _
      rw [appendWord, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        ih i (by omega)]

local notation "adjL" => fun A : C => tensorLeftAdjunction (ᘁA) A

theorem invariant_appendWord (n m : ℕ) (i : Fin (m - 1)) :
    move X (generator m i) ≫ ((adjL) (obj X n)).homEquiv (word X m) _ (appendWord X n m) =
      ((adjL) (obj X n)).homEquiv (word X m) _ (appendWord X n m) := by
  rw [← Adjunction.homEquiv_naturality_left]
  unfold move
  rw [action_generator]
  exact congrArg _ (crossing_appendWord X n m i (by omega))

/-- Multiplication from degrees `n` and `m` to degree `n + m`. -/
def mul (n m : ℕ) : obj X n ⊗ obj X m ⟶ obj X (n + m) :=
  (((adjL) (obj X n)).homEquiv (obj X m) _).symm
    (desc X (((adjL) (obj X n)).homEquiv (word X m) _ (appendWord X n m))
      (invariant_appendWord X n m))

@[reassoc (attr := simp)]
theorem π_mul (n m : ℕ) : obj X n ◁ π X m ≫ mul X n m = appendWord X n m := by
  apply (((adjL) (obj X n)).homEquiv (word X m) _).injective
  change ((adjL) (obj X n)).homEquiv _ _ ((tensorLeft _).map (π X m) ≫ mul X n m) = _
  rw [Adjunction.homEquiv_naturality_left, mul, Equiv.apply_symm_apply, π_desc]

instance epi_mul (n m : ℕ) : Epi (mul X n m) := epi_of_epi_fac (π_mul X n m)

theorem mul_unit (n : ℕ) : obj X n ◁ π X 0 ≫ mul X n 0 = (ρ_ _).hom :=
  (π_mul X n 0).trans (appendWord.eq_1 ..)

theorem mul_append (n m : ℕ) :
    obj X n ◁ append X m ≫ mul X n (m + 1) =
      (α_ _ _ _).inv ≫ mul X n m ▷ X ≫ append X (n + m) := by
  let := Functor.preservesEpimorphisms_of_adjunction ((adjL) (obj X n))
  let := Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction X (Xᘁ))
  have : Epi (π X m ▷ X) := (tensorRight X).map_epi (π X m)
  have : Epi (obj X n ◁ (π X m ▷ X)) := (tensorLeft (obj X n)).map_epi _
  apply (cancel_epi (obj X n ◁ π X m ▷ X)).mp
  rw [← whiskerLeft_comp_assoc, π_append, π_mul, appendWord,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, π_mul]

theorem append_cast {n m : ℕ} (h : n = m) :
    append X n ≫ eqToHom (congrArg (obj X) (congrArg Nat.succ h)) =
      eqToHom (congrArg (obj X) h) ▷ X ≫ append X m := by
  subst m
  simp

theorem unit_appendWord (m : ℕ) :
    π X 0 ▷ word X m ≫ appendWord X 0 m ≫ eqToHom (congrArg (obj X) (Nat.zero_add m)) =
      (λ_ (word X m)).hom ≫ π X m := by
  induction m with
  | zero =>
    change π X 0 ▷ (𝟙_ C) ≫ (ρ_ _).hom ≫ 𝟙 _ = (λ_ (𝟙_ C)).hom ≫ π X 0
    monoidal
  | succ m ih =>
    have h := congrArg (fun g => (α_ (𝟙_ C) (word X m) X).inv ≫ g ▷ X ≫ append X m) ih
    change π X 0 ▷ (word X m ⊗ X) ≫ _ ≫ _ = (λ_ (word X m ⊗ X)).hom ≫ _
    rw [appendWord, Category.assoc, Category.assoc, append_cast X (Nat.zero_add m)]
    simp only [comp_whiskerRight, Category.assoc, π_append] at h
    convert h using 1 <;> monoidal

theorem unit_mul (m : ℕ) :
    π X 0 ▷ obj X m ≫ mul X 0 m ≫ eqToHom (congrArg (obj X) (Nat.zero_add m)) =
      (λ_ (obj X m)).hom := by
  let := Functor.preservesEpimorphisms_of_adjunction ((adjL) (𝟙_ C))
  have : Epi ((𝟙_ C) ◁ π X m) := (tensorLeft (𝟙_ C)).map_epi _
  apply (cancel_epi ((𝟙_ C) ◁ π X m)).mp
  rw [whisker_exchange_assoc, π_mul_assoc, unit_appendWord, leftUnitor_naturality]

theorem mul_appendWord (n m p : ℕ) :
    mul X n m ▷ word X p ≫ appendWord X (n + m) p ≫
      eqToHom (congrArg (obj X) (Nat.add_assoc n m p)) =
    (α_ _ _ _).hom ≫ obj X n ◁ appendWord X m p ≫ mul X n (m + p) := by
  induction p with
  | zero =>
    change mul X n m ▷ (𝟙_ C) ≫ (ρ_ _).hom ≫ 𝟙 _ =
      (α_ _ _ (𝟙_ C)).hom ≫ obj X n ◁ (ρ_ _).hom ≫ mul X n m
    monoidal
  | succ p ih =>
    have h := congrArg (fun g =>
      (α_ (obj X n ⊗ obj X m) (word X p) X).inv ≫ g ▷ X ≫ append X (n + (m + p))) ih
    change mul X n m ▷ (word X p ⊗ X) ≫ _ ≫ _ =
      (α_ _ _ (word X p ⊗ X)).hom ≫ _ ≫ mul X n (m + p + 1)
    rw [appendWord, Category.assoc, Category.assoc, append_cast X (Nat.add_assoc n m p),
      appendWord, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, mul_append]
    convert h using 1 <;> monoidal

/-- Associativity with the canonical equality of total degrees. -/
theorem mul_assoc (n m p : ℕ) :
    mul X n m ▷ obj X p ≫ mul X (n + m) p ≫
      eqToHom (congrArg (obj X) (Nat.add_assoc n m p)) =
    (α_ _ _ _).hom ≫ obj X n ◁ mul X m p ≫ mul X n (m + p) := by
  let := Functor.preservesEpimorphisms_of_adjunction ((adjL) (obj X n ⊗ obj X m))
  have : Epi ((obj X n ⊗ obj X m) ◁ π X p) := (tensorLeft _).map_epi _
  apply (cancel_epi ((obj X n ⊗ obj X m) ◁ π X p)).mp
  rw [whisker_exchange_assoc, π_mul_assoc, mul_appendWord,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, π_mul]

end CatLib.Frobenius.BraidCoinvariants
