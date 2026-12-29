/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:51:02 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Support

/-! # Diagonal invariance from inversion and the even upper subgroup

We use this for the induction vector in the constant coefficient estimate
(Palcoux, *Grothendieck rings of rank 5*, Lemma 5.3). It works equally
for a vector with twist one and a vector with twists of order at most two.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N]
local notation "R" => ZMod N

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V))
local notation "S" => inversion R

theorem unit_odd_representative (u : Rˣ) : ∃ n : ℕ, Odd n ∧ (u:R) = n := by
  by_cases h : Odd (u:R).val
  · exact ⟨_, h, (ZMod.natCast_zmod_val _).symm⟩
  have ev := Nat.not_odd_iff_even.mp h
  have hN := Nat.coprime_two_left.mp
    ((ZMod.val_coe_unit_coprime u).of_dvd_left (even_iff_two_dvd.mp ev))
  exact ⟨_, ev.add_odd hN, by rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]⟩

theorem unit_one_add_two (u : Rˣ) : ∃ t : R, (u:R) = 1 + 2*t := by
  obtain ⟨_, ⟨k, rfl⟩, h⟩ := unit_odd_representative u
  exact ⟨k, by rw [h]; push_cast; ring⟩

theorem unit_sign_one_add_four (u : Rˣ) :
    ∃ t : R, (u:R) = 1 + 4*t ∨ -(u:R) = 1 + 4*t := by
  obtain ⟨_, ⟨k, rfl⟩, h⟩ := unit_odd_representative u
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨j, Or.inl (by rw [h]; push_cast; ring)⟩
  · exact ⟨-((j:R)+1), Or.inr (by rw [h]; push_cast; ring)⟩

theorem diagonal_mul {A : Type*} [CommRing A] (u v : Aˣ) :
    diagonal u * diagonal v = diagonal (u*v) := by
  apply Subtype.ext
  change !![_,0;0,_] * !![_,0;0,_] = !![_,0;0,_]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- A vector fixed by inversion and upper level two has trivial diagonal type. -/
theorem trivial_type_of_fixed (v : V) (sv : ρ S v = v) (tv : ρ (upper 2) v = v) :
    UpperType ρ 1 2 v := by
  have up (t : R) : ρ (upper (2*t)) v = v := by
    simpa only [Nat.cast_ofNat] using upper_fixed_all ρ 2 v (by simpa) t
  have low (t : R) : ρ (lower (2*t)) v = v := by
    have h := congrArg (fun g : SL(2,R) => ρ g v) (lower_inversion (2*t))
    simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, sv, ← mul_neg, up] using h
  have fix (u : Rˣ) (t : R) (hu : (u:R) = 1+4*t) : ρ (diagonal u) v = v := by
    have eq := congrArg (fun g : SL(2,R) => ρ g v) (upper_lower 2 (2*t) u (by rw [hu]; ring))
    simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, mul_assoc, up, low] at eq
    apply (ρ (lower (2*(t*(↑u⁻¹:R))))).injective
    rw [low, ← eq, tv]
  refine ⟨by simpa, fun u => ?_⟩
  rw [MulChar.one_apply_coe, one_smul]
  obtain ⟨t, h | h⟩ := unit_sign_one_add_four u
  · exact fix u t h
  · have neg : ρ (diagonal (-1 : Rˣ)) v = v := by
      rw [← inversion_sq, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, sv, sv]
    have e := congrArg (fun g : SL(2,R) => ρ g v) (diagonal_mul (-1) u)
    simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, neg_one_mul] at e
    apply (ρ (diagonal (-1 : Rˣ))).injective
    rw [e, neg]
    exact fix (-u) t h

end CatLib.CongruenceProjection
