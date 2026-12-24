/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:53:21 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Reduction

/-! # The cochain complex of an adjunction and the reduced monad bar complex
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] {U : C ⥤ D} {L : D ⥤ C}
  (a : L ⊣ U)
local notation "G" => U ⋙ L
local notation "T" => Adjunction.toMonad a
local notation "B" => Monad.comparison a
local notation "P" => fun X n => MonadBar.term (Adjunction.toMonad a) (CategoryTheory.Functor.obj U X) n
variable [Preadditive C] [Preadditive D] [U.Additive]
attribute [local instance] monadAdditive
local notation "d₀" => d (Adjunction.counit a)
local notation "tail" => fun X n => MonadBar.tail (Adjunction.toMonad a)
  (CategoryTheory.Functor.obj (B) X) n

variable (k : Type*) [CommRing k] [Linear k C] [Linear k D] [U.Linear k]
  (X Y : C) (n : ℕ)
attribute [local instance] monadLinear

/-- Reversing the order of the faces multiplies the next differential
by `(-1)^(n+1)`. Accumulate these signs, starting with the identity. -/
def reversalSign : ℕ → ℤ
  | 0 => 1
  | n+1 => reversalSign n * (-1 : ℤ)^(n+1)

theorem reversalSign_cancel (n : ℕ) :
    reversalSign (n+1) * (-1 : ℤ)^(n+1) = reversalSign n := by
  rw [reversalSign, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

theorem reversalSign_sq (n : ℕ) : reversalSign n * reversalSign n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show reversalSign (n+1) = reversalSign n * (-1 : ℤ)^(n+1) from rfl,
      mul_mul_mul_comm, ih, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

/-- Change conventions on degree `n` in any module. -/
def reversal (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V] (n : ℕ) :
    V ≃ₗ[k] V where
  toFun x := reversalSign n • x
  invFun x := reversalSign n • x
  left_inv x := by simp only [smul_smul, reversalSign_sq, one_smul]
  right_inv x := by simp only [smul_smul, reversalSign_sq, one_smul]
  map_add' x y := smul_add _ x y
  map_smul' r x := smul_comm _ r x

/-- The cochain comparison including its sign. -/
def reducedEquiv :
    (term (G) (n+1) X ⟶ Y) ≃ₗ[k] (P X n ⟶ U.obj Y) :=
  (reduceCochain a k X Y n).trans (reversal k _ n)

theorem reducedEquiv_d (f : term (G) (n+1) X ⟶ Y) :
    reducedEquiv a k X Y (n+1) (d₀ (n+1) X ≫ f) =
      MonadBar.linearDifferential (T) ((B).obj X) ((B).obj Y) k n (reducedEquiv a k X Y n f) := by
  change reversalSign (n+1) • reduceCochain a k X Y (n+1) (d₀ (n+1) X ≫ f) =
    MonadBar.linearDifferential (T) ((B).obj X) ((B).obj Y) k n
      (reversalSign n • reduceCochain a k X Y n f)
  rw [reduceCochain_d, smul_smul, reversalSign_cancel, map_zsmul]
  rfl

/-- Reduction from the central comonad convention to the usual monad bar
complex for any linear adjunction. Monadicity is not required. -/
def reductionIso :
    complex a.counit X k Y ≅ MonadBar.complex (T) ((B).obj X) ((B).obj Y) k :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (reducedEquiv a k X Y i).toModuleIso)
    (by
      intro i j h
      change i+1 = j at h
      subst j
      simp only [complex, Augmented.complex, MonadBar.complex, CochainComplex.of_d]
      ext f : 2
      exact (reducedEquiv_d a k X Y i f).symm)

end CatLib.Bar
