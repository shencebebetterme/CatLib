/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:54:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundedChart

/-! # Integral sections on the configuration charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z y : Fin n → N}
    {ρ : G →* RingAut N} {m : ℕ} {a : Form n → Nˣ}
    {i : Choice (Form n)}

def PoleBound (V : ValuationSubring ℂ) (a : Form n → Nˣ) (d : ℕ) (b : N) : Prop :=
  ∀ (i : Choice (Form n)) (l : Form n),
    (∀ j, (a j).val * (a l).val⁻¹ ∈ baseRing (scalar V N) (weight a) i) →
      (a l).val⁻¹ ^ d * b ∈ integralRing (baseRing (scalar V N) (weight a) i)

namespace Tame

variable (T : Tame V W ρ z a m)
include T

theorem nonempty : Nonempty (Fin n) :=
  ⟨⟨0,Nat.pos_of_ne_zero fun h => T.nz (by rw [h,Nat.cast_zero])⟩⟩

theorem basic {l : Form n} {D : Subring N} (c : ∀ x, scalar V N x ∈ D)
    (h : ∀ j, (a j).val * (a l).val⁻¹ ∈ D) :
    (a l).val⁻¹ ∈ D ∧ ∀ j, z j * (a l).val⁻¹ ∈ D := by
  have w (b) : form z b * (a l).val⁻¹ ∈ D := by rw [← T.val]; exact h b
  refine ⟨by simpa [form] using w none,fun j => ?_⟩
  have u : IsUnit (n:V) := (residue_ne_zero_iff_isUnit _).mp (by rw [map_natCast]; exact T.nz)
  have e (k) : (z j - z k) * (a l).val⁻¹ ∈ D := by
    by_cases o : j = k
    · rw [o,sub_self,zero_mul]; exact D.zero_mem
    exact w (some (some ⟨(j,k),o⟩))
  have v : scalar V N n * (z j * (a l).val⁻¹) ∈ D := by
    rw [map_natCast,← mul_assoc,recover,add_mul,Finset.sum_mul (s := Finset.univ)
      (f := fun k => z j - z k)]
    exact D.add_mem (w (some none)) (D.sum_mem fun k _ => e k)
  have t := D.mul_mem (c (u.unit⁻¹).val) v
  rwa [← mul_assoc,← map_mul,show (u.unit⁻¹).val * n = 1 from u.unit.inv_val,map_one,one_mul] at t

theorem poles {b : N} (h : b ∈ integralRing (poly (scalar V N) z)) :
    ∃ d, PoleBound V a d b := by
  obtain ⟨d,p⟩ := integral_degree h
  exact ⟨d,fun i _ t =>
    have r := T.basic (base_scalar _ _ i) t
    p _ _ r.1 (base_scalar _ _ i) r.2⟩

theorem saturated_int {x : N} (f : x ∈ invariants ρ) {c : ℂ}
    (h : x ∈ integralRing (baseRing (scalar V N) (weight a) i))
    (b : x / algebraMap ℂ N c ∈ W) :
    x / algebraMap ℂ N c ∈ integralRing (baseRing (scalar V N) (weight a) i) := by
  obtain ⟨y,q,p,t⟩ := T.pieces i
  rw [← piece_eq T.pos p] at h ⊢
  have r : x ∈ piece V a i y := by
    rw [← t.invariants_eq]
    exact ⟨h,fun g => f g.val⟩
  exact base_int (saturated t.chart t.gauss t.below r b)

end Tame

def LocallyBounded (V : ValuationSubring ℂ) (W : ValuationSubring N) (a : Form n → Nˣ)
    (ρ : G →* RingAut N) (d : ℕ) (x r : N) : Prop :=
  ∀ (i : Choice (Form n)) (l : Form n),
    (∀ j, (a j).val * (a l).val⁻¹ ∈ baseRing (scalar V N) (weight a) i) →
      ∃ v ∈ invariants ρ, (a l).val⁻¹ ^ d * v ∈ integralRing (baseRing (scalar V N) (weight a) i) ∧
        W.valuation (x-v) < W.valuation r

theorem form_bound (U : ValuationSubring K) {r : K} (e : 1 ≤ U.valuation r)
    (h : ∀ j, U.valuation (x j) ≤ U.valuation r) (b : Form n) :
    U.valuation (form x b) ≤ U.valuation r := by
  rcases b with _|(_|i)
  · simpa [form]
  · exact U.valuation.map_sum_le fun j _ => h j
  exact (U.valuation.map_sub _ _).trans (max_le (h _) (h _))

namespace Tame

variable (T : Tame V W ρ z a m) {d : ℕ} {s r : N}
include T

theorem growth (w : LocallyBounded V W a ρ d s r) (p : MvPolynomial (Fin n) V)
    (l : p.totalDegree ≤ d) (c : ℂ)
    (v : W.valuation (s-atVars V z p) = W.valuation (algebraMap ℂ N c))
    (m : W.valuation r ≤ W.valuation (algebraMap ℂ N c)) (nr : r ≠ 0) :
    Moderate V W z d ((s - atVars V z p) / algebraMap ℂ N c) := by
  intro U sc small b _ u h
  obtain ⟨i,j,le,rat⟩ := bounded_chart a (scalar V N) U sc
  obtain ⟨y,f,g,t⟩ := w i j rat
  have n := (W.valuation.pos_iff.mpr nr).trans_le m
  have su : W.valuation ((s-y) / algebraMap ℂ N c) < 1 := by
    rw [map_div₀,div_lt_iff₀ n,one_mul]
    exact t.trans_le m
  have l' : W.valuation (y-atVars V z p) ≤ W.valuation (algebraMap ℂ N c) := by
    have o := W.valuation.map_sub (s-atVars V z p) (s-y)
    rw [sub_sub_sub_cancel_left] at o
    exact o.trans (max_le v.le (t.le.trans m))
  have y' : (a j).val⁻¹ ^ d * (y - atVars V z p) / algebraMap ℂ N c ∈ W := by
    rw [← W.valuation_le_one_iff,map_div₀,div_le_iff₀ n,map_mul,map_pow,map_inv₀,T.val,
      form_unit T.gauss T.nz,inv_one,one_pow,one_mul,one_mul]
    exact l'
  have fy : (a j).val⁻¹ ^ d * (y - atVars V z p) ∈ invariants ρ :=
    (invariants ρ).mul_mem ((invariants ρ).pow_mem
      (fun g => by rw [map_inv₀,T.fixed _ g]) _) ((invariants ρ).sub_mem f (fixed_atVars T.gal _))
  have sub : (a j).val⁻¹ ^ d * (y - atVars V z p) ∈
      integralRing (baseRing (scalar V N) (weight a) i) := by
    obtain ⟨i1,i2⟩ := T.basic (base_scalar _ _ i) rat
    rw [mul_sub,mul_comm _ (atVars V z p)]
    exact Subring.sub_mem _ g (base_int (degree_bound i1 (base_scalar _ _ i) i2 p l))
  have m' := int_le le (T.saturated_int fy sub y')
  have f' : (a j).val⁻¹ ^ d * ((s-atVars V z p) / algebraMap ℂ N c) ∈ U := by
    have e := small _ (show W.valuation ((a j).val⁻¹ ^ d * ((s-y) / algebraMap ℂ N c)) < 1 by
      rw [map_mul,map_pow,map_inv₀,T.val,form_unit T.gauss T.nz,inv_one,one_pow,one_mul]
      exact su)
    rw [mul_div_assoc] at m'
    have a := U.toSubring.add_mem e m'
    rwa [← mul_add,← add_div,sub_add_sub_cancel] at a
  rw [← U.valuation_le_one_iff,map_mul,map_pow,map_inv₀,inv_pow,
    inv_mul_le_iff₀ (pow_pos (U.valuation.pos_iff.mpr (a j).ne_zero) _),mul_one,T.val] at f'
  exact f'.trans (pow_le_pow_left₀ zero_le (form_bound U u h j) _)

end Tame

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
