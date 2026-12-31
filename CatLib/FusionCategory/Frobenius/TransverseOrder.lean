/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:59:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParameterDivisors

/-! # Detecting inertia by a generic family of transverse loops -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed.Loops

open Filter Topology Shrinking
open scoped unitInterval
variable {α β : Type} {v : Filter α} {u : Ultrafilter β}
variable {G N : Type} [Group G] [Field N] {ρ : G →* RingAut N}
    {U : Ultrafilter α} {W : ValuationSubring N}
    {φ : N →+* Samples (U : Filter α) u} {x : N}

open MvPolynomial
variable {J : Type} [Algebra ℂ N] {z : J → N} {m : ℕ} {q : MvPolynomial J ℂ}

structure Transverse (φ : N →+* Samples (U : Filter α) u)
    (z : J → N) (q : MvPolynomial J ℂ) (m : ℕ) : Prop where
  monodromy : Winds (φ (aeval z q)) m
  vanishing : Vanishes (φ (aeval z q))
  bounded : ∀ b : MvPolynomial J ℂ, aeval z b ∈ ring φ
  leading : ∀ b : MvPolynomial J ℂ, ¬q ∣ b → Leading (φ (aeval z b))

namespace Transverse

variable (T : Transverse φ z q m) (c : Centered φ W) (p : Prime q)

include T c p

theorem divisor : Divisor z q W := by
  refine ⟨p,fun b => c.mem _ (T.bounded b),fun b => ⟨fun h => ?_,?_⟩⟩
  · by_contra d
    exact h.ne (c.value_one (T.leading _ d))
  rintro ⟨a,rfl⟩
  rw [map_mul,map_mul]
  exact (mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr
    (c.mem _ (T.bounded a)))).trans_lt (c.small _ T.vanishing)

theorem regular (hx : x ∈ IntermediateField.adjoin ℂ (range z)) (w : x ∈ W) :
    x ∈ ring φ := by
  obtain ⟨a,b,d,v⟩ := (T.divisor c p).fraction hx w
  have nz : φ (aeval z b) ≠ 0 := (T.leading b d).unit.ne_zero
  have n : aeval z b ≠ 0 := fun h => nz (by rw [h,map_zero])
  have h : Leading (φ (aeval z b)⁻¹) :=
    Leading.one.divide (T.leading b d) (by rw [← map_mul,inv_mul_cancel₀ n,map_one])
  have r := (ring φ).mul_mem (T.bounded a) (show _ ∈ ring φ from h.mem)
  rwa [← v,mul_assoc,mul_inv_cancel₀ n,mul_one] at r

theorem measured_order [Finite G] (gal : Over ρ (IntermediateField.adjoin ℂ (range z)))
    (ind : AlgebraicIndependent ℂ z) {y : N} (r : y ^ m = aeval z q)
    (h : Loop (φ x)) (w : x ∈ W) (n : x ≠ 0) :
    ∃ j : ℕ, W.valuation x = W.valuation (y^j) := by
  have D := T.divisor c p
  exact measured c gal (D.many gal.constants) (fun a f => T.regular c p ((gal.fixed _).mp f))
    (D.cyclic gal) (c.small _ T.vanishing)
    ((map_ne_zero_iff _ ind).mpr p.ne_zero) T.monodromy r h w n

theorem distinct [Finite G] (gal : Over ρ (IntermediateField.adjoin ℂ (range z)))
    (ind : AlgebraicIndependent ℂ z) {y : N} (r : y ^ m = aeval z q)
    (H : Subgroup G) (fixed : y ∈ invariants (ρ.comp H.subtype)) (loops : ∀ x, Loop (φ x)) :
    Distinct (ρ.comp H.subtype) W := by
  have D := T.divisor c p
  have u := D.many gal.constants
  have scale := scales c gal u (fun a f => T.regular c p ((gal.fixed _).mp f))
    (D.cyclic gal) (c.small _ T.vanishing)
    ((map_ne_zero_iff _ ind).mpr p.ne_zero) T.monodromy r H fixed loops
  have a : ManyUnits (ρ.comp H.subtype) W :=
    D.many (fun x g => gal.constants x g.val)
  intro g t
  apply Subtype.ext
  apply gal.faithful
  rw [Subgroup.coe_one,map_one]
  have v : W.valuation (Nat.card H : N) = 1 := by
    simpa only [map_natCast] using D.at_const (Nat.card H : ℂ)
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact finite_trivial (ρ := ρ.comp H.subtype) (a := g)
    (fun _ h => scale.strict a t h) pow_card_eq_one' v

end Transverse

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
