/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:11:59 +08:00
-/
module

public import CatLib.TensorCategory.UnitExtensionFaces
public import CatLib.CategoryTheory.Abelian.ExtensionDerivation

/-! # The factorial coefficient for a unit self-extension (EGNO 4.4.1)

Restrict EGNO's matrices to a single nilpotent endomorphism of the projective
cover. In degree n, its n-th power takes any lift of the top to n! times the
bottom. This is the iterated first-order term in the book's binomial formula.
It suffices for the contradiction and avoids a choice of basis in every degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitExtension
open CategoryTheory Limits MonoidalCategory Preadditive
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  {V P : C} {i : 𝟙_ C ⟶ V} {v : P ⟶ V}
  {p : P ⟶ 𝟙_ C} {a : End P}

/-- Each of the n possible positions contributes the same bottom vector. -/
theorem first_derivative (ha : a.asHom ≫ v = p ≫ i) (n : ℕ) :
    a.asHom ≫ first i v n = n • (p ≫ bottom i n) := by
  induction n with
  | zero => rw [first, comp_zero, zero_smul]
  | succ n ih =>
    rw [first, comp_add, ← Category.assoc, ha, Category.assoc, i_insert, ← Category.assoc,
      ← Category.assoc a.asHom, ih, nsmul_comp, Category.assoc, bottom]
    exact (add_comm _ _).trans (succ_nsmul _ _).symm

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
  {V P : C} {i : 𝟙_ C ⟶ V} {q : V ⟶ 𝟙_ C} {w : i ≫ q = 0}
  (h : (ShortComplex.mk i q w).ShortExact)
  {p : P ⟶ 𝟙_ C} {a : End P} {v : P ⟶ V}
include k h

/-- The top-to-bottom entry of the action of a power, over an arbitrary field. -/
theorem factorial_coefficient (hv : v ≫ q = p) (ha : a.asHom ≫ v = p ≫ i)
    (kill : ∀ b : P ⟶ 𝟙_ C, a.asHom ≫ b = 0)
    (n : ℕ) (x : P ⟶ tensorPowerObject V n) (hx : x ≫ top q n = p) :
    (a ^ n).asHom ≫ x = n.factorial • (p ≫ bottom i n) := by
  induction n with
  | zero =>
    rw [top, Category.comp_id] at hx
    rw [pow_zero, End.one_asHom, Category.id_comp, Nat.factorial_zero, one_smul,
      bottom, Category.comp_id, hx]
  | succ n ih =>
    -- After n steps the difference has zero projection in every position.
    let z := (a ^ n).asHom ≫ x - n.factorial • first i v (n + 1)
    have hz (j : Fin (n + 1)) : z ≫ face q n j = 0 := by
      have ht : (x ≫ face q n j) ≫ top q n = p := by rw [Category.assoc, face_top, hx]
      dsimp only [z]
      rw [sub_comp, Category.assoc, ih _ ht, nsmul_comp, first_face w hv, sub_self]
    obtain ⟨b, hb⟩ := factors_bottom k h n z hz
    -- One more application annihilates the bottom and differentiates the sum.
    have zero : a.asHom ≫ z = 0 := by rw [← hb, ← Category.assoc, kill, zero_comp]
    dsimp only [z] at zero
    rw [comp_sub, sub_eq_zero, comp_nsmul, first_derivative ha, smul_smul] at zero
    rw [pow_succ, End.mul_asHom, Category.assoc, zero, Nat.factorial_succ,
      Nat.mul_comm n.factorial]

/-- In characteristic zero the factorial coefficient rules out nilpotence. -/
theorem not_nilpotent [CharZero k] [Simple (𝟙_ C)] [Projective P] [Epi p]
    (hv : v ≫ q = p) (ha : a.asHom ≫ v = p ≫ i)
    (kill : ∀ b : P ⟶ 𝟙_ C, a.asHom ≫ b = 0) : ¬ IsNilpotent a := by
  rintro ⟨n, hn⟩
  have := epi_top k h n
  have := mono_bottom k h n
  obtain ⟨x, hx⟩ := Projective.factors p (top q n)
  have e := factorial_coefficient k h hv ha kill n x hx
  rw [hn, End.zero_asHom, zero_comp, ← Nat.cast_smul_eq_nsmul k] at e
  have fac : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have nz : p ≫ bottom i n ≠ 0 := by
    intro z
    have ep : p = 0 := (cancel_mono (bottom i n)).mp (by rw [z, zero_comp])
    exact Simple.not_isZero (𝟙_ C) (IsZero.of_epi_eq_zero p ep)
  exact smul_ne_zero fac nz e.symm

end CatLib.UnitExtension
