/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:06:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Dyadic
public import CatLib.FusionCategory.Frobenius.CyclicShift

/-! # Removing the bounded error in word coordinates

For §6 of Hexagon 2612.01644v2, take tensor powers by repeated squaring.
The coarse estimates on the blocks are uniform in the words. Regrouping
compares the paired powers with the two separate powers. No naturality
of the half-braiding in its first argument is presumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The object with `2^n` factors, parenthesized by repeated doubling. -/
def doubleWord (A : C) : ℕ → C
  | 0 => A
  | n + 1 => doubleWord A n ⊗ doubleWord A n

variable {A B D E : C}

/-- The morphism on the corresponding tensor powers. -/
def doubleMap (f : A ⟶ B) : ∀ n, doubleWord A n ⟶ doubleWord B n
  | 0 => f
  | n + 1 => doubleMap f n ⊗ₘ doubleMap f n

theorem doubleMap_id (n : ℕ) : doubleMap (𝟙 A) n = 𝟙 (doubleWord A n) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [doubleMap, ih, id_tensorHom_id]; rfl

theorem doubleMap_comp (f : A ⟶ B) (g : B ⟶ D) (n : ℕ) :
    doubleMap (f ≫ g) n = doubleMap f n ≫ doubleMap g n := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    rw [doubleMap, doubleMap, doubleMap, ih]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

variable [Preadditive C]

/-- Uniform estimates on the coordinate norm `b` of §6. The last two
inequalities allow a bounded loss in regrouping two tensor powers.
At `n = 0` they include the two estimates for a single tensor product. -/
structure BlockBounds (Word : C → Prop) where
  b : ∀ ⦃A B : C⦄, (A ⟶ B) → ℝ≥0
  K : ℝ≥0
  one_le : 1 ≤ K
  tensor : ∀ {A B}, Word A → Word B → Word (A ⊗ B)
  pos : ∀ {A B}, Word A → Word B → ∀ (f : A ⟶ B), f ≠ 0 → 0 < b f
  zero : ∀ {A B}, Word A → Word B → b (0 : A ⟶ B) = 0
  add_le : ∀ {A B}, Word A → Word B → ∀ (f g : A ⟶ B), b (f + g) ≤ max (b f) (b g)
  comp_le : ∀ {A B D}, Word A → Word B → Word D → ∀ (f : A ⟶ B) (g : B ⟶ D),
    b (f ≫ g) ≤ K * (b f * b g)
  pair_le : ∀ {A B D E}, Word A → Word B → Word D → Word E →
    ∀ (f : A ⟶ B) (g : D ⟶ E) (n : ℕ),
      b (doubleMap (f ⊗ₘ g) n) ≤ K * (b (doubleMap f n) * b (doubleMap g n))
  le_pair : ∀ {A B D E}, Word A → Word B → Word D → Word E →
    ∀ (f : A ⟶ B) (g : D ⟶ E) (n : ℕ),
      b (doubleMap f n) * b (doubleMap g n) ≤ K * b (doubleMap (f ⊗ₘ g) n)

namespace BlockBounds
variable {Word : C → Prop} (t : BlockBounds Word)

/-- The normalized exponential rate of the coordinate sizes. -/
def size (f : A ⟶ B) : ℝ≥0 := Dyadic.rate t.K fun n ↦ t.b (doubleMap f n)

include t in
theorem word (hA : Word A) (n : ℕ) : Word (doubleWord A n) := by
  induction n with
  | zero => exact hA
  | succ _ ih => exact t.tensor ih ih

theorem size_pow_le (f : A ⟶ B) (n : ℕ) :
    t.size f ^ (2 ^ n : ℕ) ≤ t.K * t.b (doubleMap f n) :=
  Dyadic.rate_pow_le _ (fun m ↦ t.b (doubleMap f m)) n

theorem le_size_pow (hA : Word A) (hB : Word B) (f : A ⟶ B) (n : ℕ) :
    t.b (doubleMap f n) ≤ t.K * t.size f ^ (2 ^ n : ℕ) := by
  apply Dyadic.le_rate_pow t.K (fun m ↦ t.b (doubleMap f m)) t.one_le _ _ n
  · intro m
    rw [pow_two]
    exact t.pair_le (t.word hA m) (t.word hB m) (t.word hA m) (t.word hB m)
      (doubleMap f m) (doubleMap f m) 0
  · intro m
    rw [pow_two]
    exact t.le_pair (t.word hA m) (t.word hB m) (t.word hA m) (t.word hB m)
      (doubleMap f m) (doubleMap f m) 0

/-- Uniform equivalence with the original block norm, independent of the word. -/
theorem compare (hA : Word A) (hB : Word B) (f : A ⟶ B) :
    t.size f ≤ t.K * t.b f ∧ t.b f ≤ t.K * t.size f := by
  simpa only [pow_zero, pow_one, doubleMap] using
    And.intro (t.size_pow_le f 0) (t.le_size_pow hA hB f 0)

theorem size_zero (hA : Word A) (hB : Word B) : t.size (0 : A ⟶ B) = 0 := by
  have h := (t.compare hA hB (0 : A ⟶ B)).1
  rw [t.zero hA hB, mul_zero] at h
  exact le_antisymm h bot_le

theorem size_pos (hA : Word A) (hB : Word B) (f : A ⟶ B) (hf : f ≠ 0) : 0 < t.size f := by
  have h := (t.pos hA hB f hf).trans_le (t.compare hA hB f).2
  exact pos_of_ne_zero fun e ↦ by simp [e] at h

/-- A uniform bound on the sizes of tensor powers is enough for contractivity. -/
theorem size_le_one (f : A ⟶ B) (M : ℝ≥0) (h : ∀ n, t.b (doubleMap f n) ≤ M) :
    t.size f ≤ 1 := by
  apply le_of_dyadic_bound (t.K * M)
  intro n
  rw [one_pow, mul_one]
  exact (t.size_pow_le f n).trans (mul_le_mul_right (h n) _)

private theorem binary_le (hA : Word A) (hB : Word B) (hD : Word D) (hE : Word E)
    (f : A ⟶ B) (g : D ⟶ E) {U V : C} (z : U ⟶ V)
    (h : ∀ n, t.b (doubleMap z n) ≤ t.K * (t.b (doubleMap f n) * t.b (doubleMap g n))) :
    t.size z ≤ t.size f * t.size g := by
  apply le_of_dyadic_bound (t.K ^ 4)
  intro n
  refine (t.size_pow_le z n).trans ?_
  calc
    _ ≤ t.K * (t.K * ((t.K * t.size f ^ (2 ^ n : ℕ)) * (t.K * t.size g ^ (2 ^ n : ℕ)))) :=
      mul_le_mul_right ((h n).trans (mul_le_mul_right
        (mul_le_mul' (t.le_size_pow hA hB f n) (t.le_size_pow hD hE g n)) _)) _
    _ = _ := by rw [mul_pow]; ring

theorem size_comp (hA : Word A) (hB : Word B) (hD : Word D) (f : A ⟶ B) (g : B ⟶ D) :
    t.size (f ≫ g) ≤ t.size f * t.size g := by
  apply t.binary_le hA hB hB hD f g
  intro n
  rw [doubleMap_comp]
  exact t.comp_le (t.word hA n) (t.word hB n) (t.word hD n) _ _

theorem size_tensor (hA : Word A) (hB : Word B) (hD : Word D) (hE : Word E)
    (f : A ⟶ B) (g : D ⟶ E) : t.size (f ⊗ₘ g) = t.size f * t.size g := by
  refine le_antisymm (t.binary_le hA hB hD hE f g _ (t.pair_le hA hB hD hE f g)) ?_
  apply le_of_dyadic_bound (t.K ^ 4)
  intro n
  rw [mul_pow]
  calc
    _ ≤ t.K ^ 2 * (t.b (doubleMap f n) * t.b (doubleMap g n)) := by
      rw [pow_two, mul_mul_mul_comm]
      exact mul_le_mul' (t.size_pow_le f n) (t.size_pow_le g n)
    _ ≤ t.K ^ 2 * (t.K * (t.K * t.size (f ⊗ₘ g) ^ (2 ^ n : ℕ))) :=
      mul_le_mul_right ((t.le_pair hA hB hD hE f g n).trans (mul_le_mul_right
        (t.le_size_pow (t.tensor hA hD) (t.tensor hB hE) _ n) _)) _
    _ = _ := by ring

end BlockBounds
end CatLib.Frobenius
