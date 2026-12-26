/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Unitarity.Linear.Resign
public import CatLib.FusionCategory.Unitarity.Linear.SignFunction

@[expose] public section
open CatLib
/-! # Positive daggers and the positive re-signing of a proper monoidal dagger -/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory DaggerCategory Limits

/-- The dagger of a `ℂ`-linear category is positive when, for every non-zero morphism
`f : X ⟶ Y` such that `f ≫ f†` is a scalar multiple `c • 𝟙 X` of the identity, the scalar `c`
is a positive real number.  In a fusion category this says that the Hermitian forms on the
morphisms out of simple objects are positive definite. -/
def IsPositiveDagger (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : ℂ), f ≠ 0 → f ≫ dagger f = c • 𝟙 X → ∃ r : ℝ, 0 < r ∧ c = r

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [AdmitsFusion ℂ C]

/-- In a fusion category with a positive dagger, the squared norm of a non-zero morphism out of
a simple object is positive. -/
theorem IsPositiveDagger.daggerNormSq_pos [DaggerCategory C] [DaggerLinear C] (h : IsPositiveDagger C) {S Y : C}
    [Simple S] {g : S ⟶ Y} (hg : g ≠ 0) : 0 < daggerNormSq g := by
  obtain ⟨r, hr, e⟩ := h g _ hg (comp_dagger_self_eq_daggerNormSq_smul g)
  rw [Complex.ofReal_injective e]
  exact hr

/-- Let `t` be a sign function on the objects, for a proper monoidal dagger, such that the
squared norm of every non-zero morphism `g : S ⟶ Y` out of a simple object has the sign
`t S * t Y`.  Then the dagger re-signed by `t` is positive. -/
theorem isPositiveDagger_resign [d : DaggerCategory C] [DaggerLinear C] [IsProperDagger C] [UnitaryMonoidalCategory C] (t : C → ℤˣ)
    (ht : ∀ (S Y : C) [Simple S] (g : S ⟶ Y), g ≠ 0 →
      0 < ((((t S * t Y : ℤˣ) : ℤ) : ℝ)) * daggerNormSq g) :
    @IsPositiveDagger C _ _ _ (d.resign t) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  intro X Y f c hf hc
  rw [resign_dagger, Linear.comp_smul] at hc
  have hX : ¬ IsZero X := fun h0 => hf (h0.eq_of_src f 0)
  obtain ⟨S, hS, i, p, hip⟩ := (HasSimpleBiproducts.decompose X).exists_simple_retract hX
  have hi : i ≠ 0 := fun h0 => id_nonzero S (by rw [← hip, h0, zero_comp])
  -- `f ≫ f†` is a scalar
  have hff : f ≫ dagger f = ((((t X * t Y : ℤˣ) : ℤ) : ℂ) * c) • 𝟙 X := by
    calc f ≫ dagger f
        = (((t X * t Y : ℤˣ) : ℤ) : ℂ) • (((t X * t Y : ℤˣ) : ℤ) : ℂ) • (f ≫ dagger f) := by
          rw [smul_smul, intUnits_mul_self_cast, one_smul]
      _ = ((((t X * t Y : ℤˣ) : ℤ) : ℂ) * c) • 𝟙 X := by rw [hc, smul_smul]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_smul] at hff
    exact hf (IsProperDagger.eq_zero_of_comp_dagger_self f hff)
  -- compare the squared norms of `i` and `i ≫ f`
  have key : ((daggerNormSq (i ≫ f) : ℝ) : ℂ) =
      (((t X * t Y : ℤˣ) : ℤ) : ℂ) * c * (daggerNormSq i : ℂ) := by
    apply smul_left_injective ℂ (id_nonzero S)
    change (daggerNormSq (i ≫ f) : ℂ) • 𝟙 S = ((((t X * t Y : ℤˣ) : ℤ) : ℂ) * c *
      (daggerNormSq i : ℂ)) • 𝟙 S
    rw [← comp_dagger_self_eq_daggerNormSq_smul, dagger_comp, Category.assoc,
      ← Category.assoc f, hff, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      comp_dagger_self_eq_daggerNormSq_smul i, smul_smul]
  have hA := ht S X i hi
  have hXY : t X * t Y = t S * t X * (t S * t Y) := by
    rw [mul_mul_mul_comm, Int.units_mul_self, one_mul]
  have hsq : ((((t S * t Y : ℤˣ) : ℤ) : ℂ)) * (((t S * t Y : ℤˣ) : ℤ) : ℂ) = 1 :=
    intUnits_mul_self_cast _
  -- the scalar `c` as a quotient of two real numbers
  have hB : (((((t S * t Y : ℤˣ) : ℤ) : ℝ) * daggerNormSq (i ≫ f) : ℝ) : ℂ) =
      c * ((((t S * t X : ℤˣ) : ℤ) : ℝ) * daggerNormSq i : ℝ) := by
    have hab : (((t X * t Y : ℤˣ) : ℤ) : ℂ) =
        (((t S * t X : ℤˣ) : ℤ) : ℂ) * (((t S * t Y : ℤˣ) : ℤ) : ℂ) := by
      rw [← Int.cast_mul, ← Units.val_mul, ← hXY]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_intCast,
      key, hab]
    linear_combination (c * (((t S * t X : ℤˣ) : ℤ) : ℂ) * (daggerNormSq i : ℂ)) * hsq
  have hB0 : (((t S * t Y : ℤˣ) : ℤ) : ℝ) * daggerNormSq (i ≫ f) ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero] at hB
    rcases mul_eq_zero.1 hB.symm with h1 | h1
    · exact hc0 h1
    · exact hA.ne' (Complex.ofReal_eq_zero.1 h1)
  have hif : i ≫ f ≠ 0 := by
    rintro h0
    rw [h0, daggerNormSq_zero, mul_zero] at hB0
    exact hB0 rfl
  have hBpos := ht S Y (i ≫ f) hif
  refine ⟨(((t S * t Y : ℤˣ) : ℤ) : ℝ) * daggerNormSq (i ≫ f) /
    ((((t S * t X : ℤˣ) : ℤ) : ℝ) * daggerNormSq i), div_pos hBpos hA, ?_⟩
  rw [Complex.ofReal_div, hB, mul_div_assoc, div_self, mul_one]
  exact Complex.ofReal_ne_zero.2 hA.ne'

/-- A proper monoidal dagger has a sign function on objects, `1` on the unit object and
multiplicative on the tensor products that are not zero, such that the dagger re-signed by it
is positive. -/
theorem exists_resign_isPositiveDagger [d : DaggerCategory C] [DaggerLinear C] [IsProperDagger C] [UnitaryMonoidalCategory C] :
    ∃ t : C → ℤˣ, t (𝟙_ C) = 1 ∧ (∀ X Y : C, ¬ IsZero (X ⊗ Y) → t (X ⊗ Y) = t X * t Y) ∧
      @IsPositiveDagger C _ _ _ (d.resign t) := by
  obtain ⟨t, h1, h2, h3⟩ := exists_sign_function (C := C)
  exact ⟨t, h1, h2, isPositiveDagger_resign t h3⟩

end CatLib.TensorCategory
