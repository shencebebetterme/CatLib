/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:27:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.SeparatingCoordinates

/-! # Coincidences on equal-characteristic curves

The coordinate equations are counted only on a horizontal component.
The other entries are recovered by the simple-root uniqueness lemma.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type} {B : Type*} [CommRing B] [IsLocalRing B]
open IsLocalRing

theorem Frame.unique (F : Frame I) {x y : I → B}
    (hx : ∀ i, atPoint x (F.rel i) = 0) (hy : ∀ i, atPoint y (F.rel i) = 0)
    (hs : ∀ i, IsUnit (atPoint x (F.slope i)))
    (hm : ∀ i, x i - y i ∈ maximalIdeal B)
    (he : ∀ i : F.coords, x i = y i) : x = y := by
  have e : x ∘ (Subtype.val : F.coords → I) = y ∘ Subtype.val := funext he
  funext i
  have a := hx i
  have b := hy i
  have u := hs i
  rw [Frame.rel,at_expand] at a
  rw [Frame.rel,at_expand,← e] at b
  rw [Frame.slope,at_expand,← Polynomial.derivative_map] at u
  exact eq_of_eval_eq_zero_of_not_isUnit_sub a b (hm i) u

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable [Finite (ResidueField R)] [CharP (ResidueField R) ℓ]
    [IsAdicComplete (maximalIdeal R) R]

/-- When all characteristic-zero points move, a fixed point of the residual
action on a sufficiently large component lifts to a nonconstant
equal-characteristic curve of fixed points. -/
theorem fixed_curve [Finite I] {p : Ideal R} [p.IsPrime] (avoid : (ℓ : R) ∉ p)
    (F : Frame I) (dim : Nat.card F.coords < (maximalIdeal (R ⧸ p)).height)
    {x y : I → R} (hm : ∀ i, x i - y i ∈ maximalIdeal R)
    (hx : ∀ i, atPoint x (F.rel i) = 0)
    (hs : ∀ i, IsUnit (atPoint x (F.slope i)))
    (hy : ∀ φ : TestPoint R ℓ, ∀ i, atPoint (φ.eval ∘ y) (F.rel i) = 0)
    (moves : ∀ φ : TestPoint R ℓ, φ.eval ∘ x ≠ φ.eval ∘ y) :
    ∃ (q : Ideal R) (_ : q.IsPrime), p ≤ q ∧ q < maximalIdeal R ∧
      Curve (R ⧸ q) ∧ CharP (R ⧸ q) ℓ ∧
      Ideal.Quotient.mk q ∘ x = Ideal.Quotient.mk q ∘ y := by
  obtain ⟨q,hq,le,lt,t,c⟩ := cut dim (fun i : F.coords => x i - y i) (fun i => hm i)
  let π := Ideal.Quotient.mk q
  have e : π ∘ x = π ∘ y := by
    apply F.unique
    · intro i
      rw [← map_at,hx,map_zero]
    · intro i
      rw [← map_at]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact le (dense avoid (fun φ => by rw [map_at]; exact hy φ i))
    · intro i
      rw [← map_at]
      exact (hs i).map π
    · intro i
      rw [comp_apply,comp_apply,← map_sub]
      change x i - y i ∈ Ideal.comap π (maximalIdeal (R ⧸ q))
      rw [maximalIdeal_comap]
      exact hm i
    · intro i
      exact sub_eq_zero.mp (by rw [comp_apply,comp_apply,← map_sub]
                               exact Ideal.Quotient.eq_zero_iff_mem.mpr (t i))
  refine ⟨q,hq,le,lt,c,?_,e⟩
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : ℓ.Prime)).mpr
  rw [← map_natCast π]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  by_contra n
  obtain ⟨φ,v⟩ := point_on c n
  apply moves φ
  funext i
  rw [comp_apply,comp_apply,← sub_eq_zero,← map_sub,v,← Ideal.Quotient.eq_zero_iff_mem,map_sub]
  exact sub_eq_zero.mpr (congrFun e i)

end CatLib.Frobenius.Deformation
