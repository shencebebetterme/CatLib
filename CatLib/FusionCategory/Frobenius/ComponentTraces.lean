/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:55:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PoleBound

/-! # Polynomial approximation to the trace over a union of components -/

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

variable (T : Tame V W ρ z a m)
include T

namespace Tame

variable {d : ℕ} {r b x : N} {u : G → N}

theorem integral_bounded (h : b ∈ integralRing (poly (scalar V N) z)) : b ∈ bounded ρ W := by
  have le : poly (scalar V N) z ≤ invariants ρ := poly_le
    (fun a => T.gal.constants a.val) T.fixed_var
  exact bounded_iff.mpr fun g => int_le (poly_le T.gauss.spec T.gauss.vars)
    (int_stable le g _ h)

variable [Fintype G] [Infinite (ResidueField V)]

omit [Infinite (ResidueField V)] in
theorem close (h : b ∈ integralRing (poly (scalar V N) z)) (s : Near ρ W u x r) :
    W.valuation ((∑ g, ρ g b * u g) - orbitSum ρ (b*x)) < W.valuation r := by
  have nr := (zero_le.trans_lt (s 1)).ne'
  rw [Valuation.map_sub_swap,orbitSum,← Finset.sum_sub_distrib]
  apply W.valuation.map_sum_lt nr
  intro g _
  rw [map_mul (ρ g),← mul_sub,map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).mpr
    (bounded_iff.mp (T.integral_bounded h) g))).trans_lt (s g)

theorem local_trace (h : b ∈ integralRing (poly (scalar V N) z)) (p : PoleBound V a d b)
    (cof : Cofinal W) (bin : Binary u) (v : Near ρ W u x 1) (n : r ≠ 0) :
    LocallyBounded V W a ρ d (∑ g, ρ g b * u g) r := by
  intro i l t
  obtain ⟨y,m,w⟩ := T.lifting cof bin v i r n
  refine ⟨_,sum_fixed _ _,?_,T.close h w⟩
  have e : (a l).val⁻¹ ^ d ∈ invariants ρ :=
    (invariants ρ).pow_mem (fun g => by rw [map_inv₀,T.fixed _ g]) _
  rw [← sum_scale e,← mul_assoc]
  exact Subring.sum_mem _ fun g _ =>
    int_stable (T.base_fix i) g _ (Subring.mul_mem _ (p i l t) m)

theorem functions (h : b ∈ integralRing (poly (scalar V N) z))
    (cof : Cofinal W) (bin : Binary u) (v : Near ρ W u x 1) :
    ∃ d : ℕ, ∀ r : N, r ≠ 0 → ∃ p : MvPolynomial (Fin n) V, p.totalDegree ≤ d ∧
      W.valuation ((∑ g, ρ g b * u g) - atVars V z p) < W.valuation r := by
  obtain ⟨d,po⟩ := T.poles h
  refine ⟨d,fun r n => ?_⟩
  obtain ⟨y,hy,w⟩ := T.lifting cof bin v (anyChoice _) r n
  let s := orbitSum ρ (b*y)
  have m : y ∈ bounded ρ W := by
    obtain ⟨z',_,p,t⟩ := T.pieces (anyChoice _)
    rw [← piece_eq T.pos p] at hy
    exact t.all_bounded T.pos T.gal.constants (fun j => T.base_fix _ (p j)) hy
  have sw : s ∈ W := sum_bounded (Subring.mul_mem _ (T.integral_bounded h) m)
  have c := T.close h w
  have l : LocallyBounded V W a ρ d s r := by
    intro i j t
    obtain ⟨x,hx,f,e⟩ := T.local_trace h po cof bin v n i j t
    refine ⟨x,hx,f,?_⟩
    rw [Valuation.map_sub_swap] at c
    rw [← sub_add_sub_cancel _ (∑ g, ρ g b * u g) x]
    exact (W.valuation.map_add _ _).trans_lt (max_lt c e)
  have := T.nonempty
  obtain ⟨f,t,j⟩ := T.gauss.approximation (d := d) n sw ((T.gal.fixed _).mp (sum_fixed _ _))
    (fun p m u a b => T.growth l p m u a b n)
  refine ⟨f,t,?_⟩
  rw [← sub_add_sub_cancel _ s (atVars V z f)]
  exact (W.valuation.map_add _ _).trans_lt (max_lt c j)

end Tame

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
