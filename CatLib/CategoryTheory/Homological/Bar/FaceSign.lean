/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:22:54 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ReductionIso

/-! # The convention for the isomorphism in GHS Remark 4.4
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits

/-- Normalization with sign + in degrees 1 and 2, and − in degrees 0 and 3. -/
def faceSign (n : ℕ) := -reversalSign n

theorem faceSign_succ (n : ℕ) : faceSign (n+1) = faceSign n * (-1 : ℤ)^(n+1) := by
  rw [faceSign, faceSign, reversalSign, neg_mul]

theorem faceSign_add_two (n : ℕ) : faceSign (n+2) = -faceSign n := by
  rw [faceSign_succ, faceSign_succ, pow_succ (-1 : ℤ) (n+1), ← mul_assoc,
    mul_assoc (faceSign n), ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one, mul_neg_one]

theorem faceSign_mod (n : ℕ) :
    faceSign n = if n % 4 = 1 ∨ n % 4 = 2 then 1 else -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    rw [Nat.add_comm, faceSign_add_two (m+2), faceSign_add_two, neg_neg, ih m (by omega),
      Nat.add_mod_right]

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] {U : C ⥤ D} {L : D ⥤ C}
  (a : L ⊣ U) [Preadditive C] [Preadditive D] [U.Additive]
  (k : Type*) [CommRing k] [Linear k C] [Linear k D] [U.Linear k] (X Y : C)
attribute [local instance] monadAdditive monadLinear
set_option backward.isDefEq.respectTransparency false

/-- The comparison with the overall sign chosen as in GHS Remark 4.4. -/
def faceIso :
    complex a.counit X k Y ≅
      MonadBar.complex a.toMonad ((Monad.comparison a).obj X) ((Monad.comparison a).obj Y) k where
  hom := -(reductionIso a k X Y).hom
  inv := -(reductionIso a k X Y).inv
  hom_inv_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.hom_inv_id]
  inv_hom_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.inv_hom_id]

theorem faceIso_apply (n : ℕ) (f : term (U ⋙ L) (n+1) X ⟶ Y) :
    (faceIso a k X Y).hom.f n f = faceSign n • reduceCochain a k X Y n f := by
  rw [faceSign, neg_smul]
  rfl

end CatLib.Bar
