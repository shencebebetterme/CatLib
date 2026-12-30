/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:30:27 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricOrder
public import CatLib.GroupTheory.PreMetricReduction

/-! # Detecting the characteristic part by isotropic subgroups

The kernel of the radical character is isotropic and its index stays
nonzero in the field. Thus the ambient group has order invertible in
the field exactly when all isotropic subgroups do.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm

variable {k G : Type*} [Field k] [CommGroup G] [Finite G] (Q : PreMetricForm k G)

/-- Only the isotropic kernel inside the radical can contribute a
factor divisible by the characteristic. -/
theorem card_ne_zero_iff_radical_kernel :
    (Nat.card G : k) ≠ 0 ↔ (Nat.card Q.radicalCharacter.ker : k) ≠ 0 := by
  let χ := Q.radicalCharacter
  let : Finite χ.range := Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  have ne : (Nat.card χ.range : k) ≠ 0 :=
    card_ne_zero_of_separating_characters (fun _ : Unit => χ.range.subtype)
      (fun x h => Subtype.ext (h ()))
  rw [← Q.radical.index_mul_card, ← Subgroup.card_ker_mul_card_range χ,
    Nat.cast_mul, Nat.cast_mul, mul_ne_zero_iff, mul_ne_zero_iff,
    and_iff_right Q.radical_index_ne_zero, and_iff_left ne]

theorem card_ne_zero_iff_isotropic :
    (Nat.card G : k) ≠ 0 ↔ ∀ H : Q.IsotropicSubgroups, (Nat.card H.val : k) ≠ 0 := by
  constructor
  · intro h H
    rw [← H.val.card_mul_index, Nat.cast_mul] at h
    exact (mul_ne_zero_iff.mp h).1
  intro h
  let K := Q.radicalCharacter.ker
  let S := K.map Q.radical.subtype
  have iso : Q.IsIsotropic S := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  apply Q.card_ne_zero_iff_radical_kernel.mpr
  have eq := h ⟨S,iso⟩
  change (Nat.card (K.map Q.radical.subtype) : k) ≠ 0 at eq
  rwa [Subgroup.card_map_of_injective Q.radical.subtype_injective] at eq

end CatLib.PreMetricForm
