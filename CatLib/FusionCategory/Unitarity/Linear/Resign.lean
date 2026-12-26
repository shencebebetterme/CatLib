/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Unitarity.Linear
public import CatLib.TensorCategory.AssociatorTwist
public import Mathlib.Data.Int.Order.Units

@[expose] public section
open CatLib
/-!
# Re-signing a dagger by a sign function on objects

Let `C` be a `ℂ`-linear category with a dagger `f ↦ f†` and let `u` assign a sign `u X = ±1` to
every object.  Then `f ↦ (u X * u Y) • f†`, for `f : X ⟶ Y`, is again a dagger.  If the dagger of a
fusion category `C` is a proper monoidal dagger, `u` takes the value `1` on the unit object and `u`
is multiplicative on the tensor products that are not zero, the re-signed dagger is a proper
monoidal dagger as well: in every law the signs cancel, and on zero objects both sides vanish.  A
unitary braiding remains unitary.

## Main definitions

* `CatLib.DaggerCategory.resign d u`: the dagger `d` re-signed by `u`.

## Main results

* `CatLib.isProperMonoidalDagger_resign`: re-signing a proper monoidal dagger by a
  multiplicative sign function gives a proper monoidal dagger.
* `CatLib.resign_dagger_braiding`: it keeps a unitary braiding unitary.
-/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Limits

/-- A sign, as a complex number, is fixed by complex conjugation. -/
theorem conj_intUnits (s : ℤˣ) : starRingEnd ℂ ((s : ℤ) : ℂ) = ((s : ℤ) : ℂ) :=
  map_intCast (starRingEnd ℂ) _

/-- A sign, as a complex number, squares to one. -/
theorem intUnits_mul_self_cast (s : ℤˣ) : (((s : ℤ) : ℂ)) * ((s : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- A sign, as a complex number, is not zero. -/
theorem intUnits_cast_ne_zero (s : ℤˣ) : (((s : ℤ) : ℂ)) ≠ 0 := fun h => by
  have := intUnits_mul_self_cast s
  rw [h, zero_mul] at this
  exact zero_ne_one this

end CatLib.TensorCategory

namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory

section Dagger

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- The dagger `d` re-signed by a sign function `u` on objects: the adjoint of `f : X ⟶ Y` is
`(u X * u Y) • f†`.  It is a dagger because signs are real and square to one. -/
@[instance_reducible]
def DaggerCategory.resign (d : DaggerCategory C) [DaggerLinear C] (u : C → ℤˣ) : DaggerCategory C where
  dagger {X Y} f := (((u X * u Y : ℤˣ) : ℤ) : ℂ) • d.dagger f
  dagger_id X := by
    rw [Int.units_mul_self, Units.val_one, Int.cast_one, one_smul, d.dagger_id]
  dagger_comp {X Y Z} f g := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, d.dagger_comp]
    congr 1
    have h : u X * u Z = u X * u Y * (u Y * u Z) := by
      rw [mul_assoc, ← mul_assoc (u Y), Int.units_mul_self, one_mul]
    rw [h]
    push_cast
    ring
  dagger_dagger {X Y} f := by
    rw [DaggerLinear.smul, Complex.star_def, smul_smul, d.dagger_dagger, conj_intUnits, mul_comm (u Y),
      intUnits_mul_self_cast, one_smul]

/-- The re-signed adjoint of `f : X ⟶ Y` is `(u X * u Y) • f†`. -/
theorem DaggerCategory.resign_dagger (d : DaggerCategory C) [DaggerLinear C] (u : C → ℤˣ) {X Y : C}
    (f : X ⟶ Y) :
    (d.resign u).dagger f = (((u X * u Y : ℤˣ) : ℤ) : ℂ) • d.dagger f :=
  rfl

/-- Real signs preserve the conjugate linearity of the dagger. -/
theorem DaggerCategory.resignLinear (d : DaggerCategory C) [DaggerLinear C] (u : C → ℤˣ) :
    @DaggerLinear C _ _ _ (d.resign u) := by
  refine @DaggerLinear.mk C _ _ _ (d.resign u) (fun {_ _} f g => ?_) (fun {_ _} z f => ?_)
  · rw [d.resign_dagger, d.resign_dagger, d.resign_dagger, DaggerLinear.add, smul_add]
  · rw [d.resign_dagger, d.resign_dagger, DaggerLinear.smul, smul_comm]

end Dagger

private theorem eq_zero_of_ne_zero_of_smul {A : Type*} [AddCommGroup A] [Module ℂ A] {z : ℂ} {a : A} (hz : z ≠ 0) (h : z • a = 0) : a = 0 := by
  rw [← inv_smul_smul₀ hz a, h, smul_zero]

open CategoryTheory MonoidalCategory Limits CatLib.TensorCategory DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- Re-signing a proper monoidal dagger of a fusion category by a sign function that is `1` on the
unit object and multiplicative on non-zero tensor products gives a proper monoidal dagger. -/
theorem isProperMonoidalDagger_resign [AdmitsFusion ℂ C] [d : DaggerCategory C] [DaggerLinear C]
    [IsProperDagger C] [UnitaryMonoidalCategory C] (u : C → ℤˣ) (hu₁ : u (𝟙_ C) = 1)
    (hu : ∀ X Y : C, ¬ IsZero (X ⊗ Y) → u (X ⊗ Y) = u X * u Y) :
    @IsProperDagger C _ _ (d.resign u) ∧
      @UnitaryMonoidalCategory C _ _ (d.resign u) := by
  have : MonoidalPreadditive C := AdmitsMultitensor.monoidalPreadditive ℂ
  have : MonoidalLinear ℂ C := AdmitsMultitensor.monoidalLinear
  have hzl : ∀ {X : C} (_ : IsZero X) (Y : C), IsZero (X ⊗ Y) := fun {X} hX Y => by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (IsZero.iff_id_eq_zero X).1 hX,
      MonoidalPreadditive.zero_whiskerRight]
  have hzr : ∀ (X : C) {Y : C} (_ : IsZero Y), IsZero (X ⊗ Y) := fun X {Y} hY => by
    rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, (IsZero.iff_id_eq_zero Y).1 hY,
      MonoidalPreadditive.whiskerLeft_zero]
  have hone : ∀ s : ℤˣ, s * s = 1 := Int.units_mul_self
  have hu₃ : ∀ X Y Z : C, ¬ IsZero ((X ⊗ Y) ⊗ Z) →
      u ((X ⊗ Y) ⊗ Z) * u (X ⊗ (Y ⊗ Z)) = 1 := fun X Y Z h => by
    have h1 : ¬ IsZero (X ⊗ Y) := fun h0 => h (hzl h0 Z)
    have h2 : ¬ IsZero (X ⊗ (Y ⊗ Z)) := fun h0 => h (h0.of_iso (α_ X Y Z))
    have h3 : ¬ IsZero (Y ⊗ Z) := fun h0 => h2 (hzr X h0)
    rw [hu _ _ h, hu _ _ h1, hu _ _ h2, hu _ _ h3, ← mul_assoc (u X) (u Y) (u Z), hone]
  refine ⟨@IsProperDagger.mk C _ _ (d.resign u) (fun {X Y} f h => ?_),
    @UnitaryMonoidalCategory.mk C _ _ (d.resign u)
      (fun {W Y X Z} f g => ?_) (fun X Y Z => ?_) (fun X => ?_) (fun X => ?_)⟩
  · rw [resign_dagger, Linear.smul_comp] at h
    exact IsProperDagger.eq_zero_of_dagger_comp_self f
      (eq_zero_of_ne_zero_of_smul (intUnits_cast_ne_zero _) h)
  · rw [resign_dagger, resign_dagger, resign_dagger, UnitaryMonoidalCategory.tensor_dagger,
      Twist.smul_tensorHom, Twist.tensorHom_smul, smul_smul]
    by_cases h1 : IsZero (W ⊗ Y)
    · rw [h1.eq_of_tgt (d.dagger f ⊗ₘ d.dagger g) 0, smul_zero, smul_zero]
    by_cases h2 : IsZero (X ⊗ Z)
    · rw [h2.eq_of_src (d.dagger f ⊗ₘ d.dagger g) 0, smul_zero, smul_zero]
    rw [hu _ _ h1, hu _ _ h2]
    congr 1
    push_cast
    ring
  · unfold IsUnitaryIso
    rw [resign_dagger, UnitaryMonoidalCategory.dagger_associator]
    by_cases h : IsZero ((X ⊗ Y) ⊗ Z)
    · rw [h.eq_of_tgt (α_ X Y Z).inv 0, smul_zero]
    · rw [hu₃ X Y Z h, Units.val_one, Int.cast_one, one_smul]
  · unfold IsUnitaryIso
    rw [resign_dagger, UnitaryMonoidalCategory.dagger_leftUnitor]
    by_cases h : IsZero (𝟙_ C ⊗ X)
    · rw [h.eq_of_tgt (λ_ X).inv 0, smul_zero]
    · rw [hu _ _ h, hu₁, one_mul, hone, Units.val_one, Int.cast_one, one_smul]
  · unfold IsUnitaryIso
    rw [resign_dagger, UnitaryMonoidalCategory.dagger_rightUnitor]
    by_cases h : IsZero (X ⊗ 𝟙_ C)
    · rw [h.eq_of_tgt (ρ_ X).inv 0, smul_zero]
    · rw [hu _ _ h, hu₁, mul_one, hone, Units.val_one, Int.cast_one, one_smul]

/-- Re-signing a dagger by a sign function that is multiplicative on non-zero tensor products keeps
a unitary braiding unitary. -/
theorem resign_dagger_braiding [BraidedCategory C] [d : DaggerCategory C] [DaggerLinear C] (u : C → ℤˣ)
    (hu : ∀ X Y : C, ¬ IsZero (X ⊗ Y) → u (X ⊗ Y) = u X * u Y) {X Y : C}
    (hβ : d.dagger (β_ X Y).hom = (β_ X Y).inv) :
    (d.resign u).dagger (β_ X Y).hom = (β_ X Y).inv := by
  rw [resign_dagger, hβ]
  by_cases h : IsZero (X ⊗ Y)
  · rw [h.eq_of_tgt (β_ X Y).inv 0, smul_zero]
  · rw [hu _ _ h, hu _ _ fun h0 => h (h0.of_iso (β_ X Y)), mul_comm (u Y), Int.units_mul_self,
      Units.val_one, Int.cast_one, one_smul]

end CatLib
