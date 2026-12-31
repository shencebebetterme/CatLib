/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:48:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BestPolynomials
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Bounds at infinity for a rational function in independent variables -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open MvPolynomial
variable {J k N : Type} [Field k] [Field N] [Algebra k N]
    {z : J → N} {x : N} {p q : MvPolynomial J k}

def infinity (k : Type) [Field k] [Algebra k N] (z : J → N) : Subring N where
  carrier := {x | ∃ p q : MvPolynomial J k, q ≠ 0 ∧
    p.totalDegree ≤ q.totalDegree ∧ x * aeval z q = aeval z p}
  one_mem' := ⟨1,1,one_ne_zero,le_rfl,one_mul _⟩
  zero_mem' := ⟨0,1,one_ne_zero,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨p,q,n,h,e⟩ ⟨r,s,v,l,u⟩
    refine ⟨p*s+r*q,q*s,mul_ne_zero n v,?_,?_⟩
    · rw [totalDegree_mul_of_isDomain n v]
      apply (totalDegree_add _ _).trans
      exact max_le ((totalDegree_mul _ _).trans (Nat.add_le_add_right h _))
        ((totalDegree_mul _ _).trans (by rw [add_comm]; exact Nat.add_le_add_left l _))
    rw [map_mul,map_add,map_mul,map_mul,add_mul,← mul_assoc,e,mul_comm (aeval z q),← mul_assoc,u]
  neg_mem' := by
    rintro x ⟨p,q,n,h,e⟩
    exact ⟨-p,q,n,by rwa [totalDegree_neg],by rw [neg_mul,map_neg,e]⟩
  mul_mem' := by
    rintro x y ⟨p,q,n,h,e⟩ ⟨r,s,v,l,u⟩
    exact ⟨p*r,q*s,mul_ne_zero n v,by
      rw [totalDegree_mul_of_isDomain n v]; exact (totalDegree_mul _ _).trans (Nat.add_le_add h l),
      by rw [map_mul,map_mul,mul_mul_mul_comm,e,u]⟩

variable (ind : AlgebraicIndependent k z)
include ind

theorem fraction_infinity (n : q ≠ 0) :
    aeval z p / aeval z q ∈ infinity k z ↔ p.totalDegree ≤ q.totalDegree := by
  have b : aeval z q ≠ 0 := (map_eq_zero_iff _ ind).not.mpr n
  refine ⟨?_,fun h => ⟨p,q,n,h,div_mul_cancel₀ _ b⟩⟩
  rintro ⟨a,d,v,h,e⟩
  by_cases t : p = 0
  · simp [t]
  have eq : p*d = a*q := by
    apply ind
    rw [map_mul,map_mul,← e,div_mul_eq_mul_div,div_mul_cancel₀ _ b]
  have w := totalDegree_mul_of_isDomain t v
  rw [eq] at w
  have u := (totalDegree_mul a q).trans (Nat.add_le_add_right h _)
  omega

omit ind in
theorem valuation_above {D : Subring N} (n : x ∉ D) (m : x⁻¹ ∈ D) :
    ∃ U : ValuationSubring N, D ≤ U.toSubring ∧ x ∉ U := by
  let y : D := ⟨_,m⟩
  have nu : y ∈ nonunits D := by
    intro u
    have t : D.subtype (u.unit⁻¹).val = x := by
      rw [show D.subtype (u.unit⁻¹).val = ((Units.map D.subtype.toMonoidHom u.unit)⁻¹).val from rfl,
        Units.val_inv_eq_inv_val]
      exact inv_inv x
    exact n (t ▸ (u.unit⁻¹).val.2)
  obtain ⟨I,max,b⟩ := exists_max_ideal_of_mem_nonunits nu
  let _ : Field (D ⧸ I) := Ideal.Quotient.field _
  obtain ⟨U,v,h⟩ := center D.subtype_injective (Ideal.Quotient.mk I)
  refine ⟨U,fun a m => v ⟨a,m⟩,fun a => ?_⟩
  have u : U.valuation x⁻¹ < 1 := (h y).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr b)
  have z : x ≠ 0 := fun e => n (by rw [e]; exact D.zero_mem)
  rw [map_inv₀] at u
  exact ((inv_lt_one₀ (U.valuation.pos_iff.mpr z)).mp u).not_ge
    ((U.valuation_le_one_iff _).mpr a)

def Growth (k : Type) [Field k] [Algebra k N] (z : J → N) (d : ℕ) (x : N) : Prop :=
  ∀ U : ValuationSubring N, (∀ a, algebraMap k N a ∈ U) →
    ∀ r : N, 1 ≤ U.valuation r → (∀ i, U.valuation (z i) ≤ U.valuation r) →
      U.valuation x ≤ U.valuation r ^ d

variable {d : ℕ}

theorem Growth.degree_bound [Nonempty J] (t : Growth k z d (aeval z p)) :
    p.totalDegree ≤ d := by
  by_contra! b
  let j := Classical.arbitrary J
  let r : MvPolynomial J k := X j ^ d
  have small : r.totalDegree ≤ d := (totalDegree_pow _ d).trans (by simp)
  have nz : r ≠ 0 := pow_ne_zero _ (X_ne_zero j)
  have n : p ≠ 0 := fun e => by simp [e] at b
  have u := mt (fraction_infinity (p := p) ind nz).mp ((small.trans_lt b).not_ge)
  have v := (fraction_infinity (p := r) ind n).mpr (small.trans b.le)
  rw [← inv_div] at v
  obtain ⟨U,h,q⟩ := valuation_above u v
  have c (a : k) : algebraMap k N a ∈ U := h ⟨C a,1,one_ne_zero,by simp,by simp⟩
  have l (a : MvPolynomial J k) (m : a.totalDegree ≤ 1) :
      U.valuation (aeval z a) ≤ U.valuation (z j) := by
    have e := (fraction_infinity (p := a) ind (X_ne_zero j)).mpr (by simpa)
    rw [aeval_X] at e
    have t := (U.valuation_le_one_iff _).mpr (h e)
    have jn : z j ≠ 0 := by
      rw [← aeval_X (R := k) z j]
      exact (map_eq_zero_iff _ ind).not.mpr (X_ne_zero _)
    rwa [map_div₀,div_le_iff₀ (U.valuation.pos_iff.mpr jn),one_mul] at t
  apply q
  rw [← U.valuation_le_one_iff,map_div₀,div_le_iff₀ (U.valuation.pos_iff.mpr
    ((map_eq_zero_iff _ ind).not.mpr nz)),one_mul,show aeval z r = z j ^ d by simp [r],map_pow]
  exact t U c _ (by simpa using l 1 (by simp)) (fun i => by simpa using l (X i) (by simp))

theorem Growth.polynomial [Nonempty J] (r : x ∈ fixedField k z)
    (t : Growth k z d x) :
    ∃ p : MvPolynomial J k, p.totalDegree ≤ d ∧ x = aeval z p := by
  obtain ⟨a,b,n,rel,e⟩ := Axis.rational_fraction r
  have u : IsUnit b := by
    by_contra h
    obtain ⟨q,p,v⟩ := WfDvdMonoid.exists_irreducible_factor h n
    obtain ⟨U,l⟩ := divisor_exists ind p.prime
    have w : U.valuation x ≤ 1 := by
      have c := t U (fun a => by rw [← aeval_C z a]; exact l.mem _) 1
        (map_one _).ge (fun j => by
          rw [map_one,← aeval_X (R := k) z j]; exact (U.valuation_le_one_iff _).mpr (l.mem _))
      rwa [map_one,one_pow] at c
    have g : U.valuation (aeval z a) < 1 := by
      rw [← e,map_mul]
      exact (mul_le_of_le_one_right zero_le w).trans_lt ((l.small b).mpr v)
    exact p.not_isUnit (rel ((l.small _).mp g) v)
  have eq : x = aeval z ((u.unit⁻¹).val * a) := by
    rw [map_mul,← e,← mul_assoc,← map_mul,show (u.unit⁻¹).val * b = 1 from u.unit.inv_val,
      map_one,one_mul]
  exact ⟨_,Growth.degree_bound ind (eq ▸ t),eq⟩

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
