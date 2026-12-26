/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen

Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Tensor powers, concatenation and rebracketing

The empty word is the unit object. The extra factor in a successor power
is on the left, so concatenation recurses on the length of its first word.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

namespace CatLib

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The right-associated tensor power of `X`, with the unit in degree zero. -/
def tensorPowerObject (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X ⊗ tensorPowerObject X n

/-- The rebracketing isomorphism `V^⊗n ⊗ V ≅ V^⊗(n+1)`, made of associators and unitors alone. -/
def tensorPowerShift (V : C) : ∀ n : ℕ, tensorPowerObject V n ⊗ V ≅ V ⊗ tensorPowerObject V n
  | 0 => λ_ V ≪≫ (ρ_ V).symm
  | n + 1 => α_ V (tensorPowerObject V n) V ≪≫ whiskerLeftIso V (tensorPowerShift V n)

/-- Concatenate right-associated powers, retaining the left recursion
of the tensor word. -/
def tensorPowerConcat (T : C) : (a b : ℕ) →
    tensorPowerObject T a ⊗ tensorPowerObject T b ≅ tensorPowerObject T (b+a)
  | 0, b => λ_ (tensorPowerObject T b)
  | a+1, b => (α_ T (tensorPowerObject T a) (tensorPowerObject T b)) ≪≫
      whiskerLeftIso T (tensorPowerConcat T a b)

private theorem power_cast_succ (T : C) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (tensorPowerObject T) (congrArg Nat.succ h)) =
      T ◁ eqToHom (congrArg (tensorPowerObject T) h) := by subst b; simp [tensorPowerObject]

private theorem powerConcat_assoc (T : C) (a b c : ℕ) :
    (tensorPowerConcat T a b).hom ▷ tensorPowerObject T c ≫ (tensorPowerConcat T (b+a) c).hom =
      (α_ _ _ _).hom ≫ tensorPowerObject T a ◁ (tensorPowerConcat T b c).hom ≫
        (tensorPowerConcat T a (c+b)).hom ≫
          eqToHom (congrArg (tensorPowerObject T) (Nat.add_assoc c b a)) := by
  induction a with
  | zero =>
    simp only [Nat.add_zero, tensorPowerConcat, tensorPowerObject, eqToHom_refl, Category.comp_id]
    monoidal
  | succ a ih =>
    rw [show eqToHom (congrArg (tensorPowerObject T) (Nat.add_assoc c b (a+1))) =
      T ◁ eqToHom (congrArg (tensorPowerObject T) (Nat.add_assoc c b a)) from
        power_cast_succ T (Nat.add_assoc c b a)]
    simp only [Nat.add_succ, tensorPowerConcat, Iso.trans_hom, whiskerLeftIso_hom, tensorPowerObject]
    calc
      _ = 𝟙 _ ⊗≫ T ◁ ((tensorPowerConcat T a b).hom ▷ tensorPowerObject T c ≫
          (tensorPowerConcat T (b+a) c).hom) := by monoidal
      _ = _ := by rw [ih]; monoidal

/-- The concatenation comparison with an explicitly specified total. -/
def powerCut (T : C) (a b n : ℕ) (h : b+a = n) :
    tensorPowerObject T a ⊗ tensorPowerObject T b ≅ tensorPowerObject T n :=
  tensorPowerConcat T a b ≪≫ eqToIso (congrArg (tensorPowerObject T) h)

/-- The two orders of concatenation agree after applying the associator. -/
theorem powerCut_assoc (T : C) (a b c ab bc n : ℕ)
    (hab : b+a = ab) (hbc : c+b = bc) (hl : c+ab = n) (hr : bc+a = n) :
    (powerCut T a b ab hab).hom ▷ tensorPowerObject T c ≫ (powerCut T ab c n hl).hom =
      (α_ _ _ _).hom ≫ tensorPowerObject T a ◁ (powerCut T b c bc hbc).hom ≫
        (powerCut T a bc n hr).hom := by
  subst ab; subst bc; subst n
  simpa [powerCut] using powerConcat_assoc T a b c

/-- Concatenating with the empty word is the right unitor. -/
theorem tensorPowerConcat_unit (T : C) (n : ℕ) :
    (tensorPowerConcat T n 0 ≪≫ eqToIso (congrArg (tensorPowerObject T) (Nat.zero_add n))).hom =
      (ρ_ (tensorPowerObject T n)).hom := by
  induction n with
  | zero => dsimp [tensorPowerConcat, tensorPowerObject]; monoidal
  | succ n ih =>
    change (tensorPowerConcat T (n+1) 0).hom ≫
      eqToHom (congrArg (tensorPowerObject T) (Nat.zero_add (n+1))) = _
    rw [show eqToHom (congrArg (tensorPowerObject T) (Nat.zero_add (n+1))) =
      T ◁ eqToHom (congrArg (tensorPowerObject T) (Nat.zero_add n)) from
        power_cast_succ T (Nat.zero_add n)]
    change (tensorPowerConcat T n 0).hom ≫ eqToHom (congrArg (tensorPowerObject T) (Nat.zero_add n)) = _ at ih
    simp only [tensorPowerConcat, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp]
    rw [ih]; dsimp only [tensorPowerObject]; monoidal

/-- Splitting a tensor word of length `m + n` after the first `m` factors. -/
def tensorPowerSplit (X : C) (m n : ℕ) :
    tensorPowerObject X (m + n) ≅ tensorPowerObject X m ⊗ tensorPowerObject X n :=
  (powerCut X m n (m + n) (Nat.add_comm n m)).symm

end CatLib
