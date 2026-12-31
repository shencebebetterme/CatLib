/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:28:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuationCharts

/-! # Connectedness via normalized charts over an algebraically closed valued field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
    {D : Subring N} {u r x : N}


namespace Covered

variable (C : Covered V W ρ z)
include C

theorem moderate {s : N} {d : ℕ}
    (local_sum : ∀ D u, IntegralChart V W ρ z D u →
      ∃ y ∈ invariants ρ, u ^ d * y ∈ integralRing D ∧ W.valuation (s-y) < W.valuation r)
    (p : MvPolynomial J V) (l : p.totalDegree ≤ d) (c : k)
    (v : W.valuation (s-atVars V z p) = W.valuation (algebraMap k N c))
    (m : W.valuation r ≤ W.valuation (algebraMap k N c)) (nr : r ≠ 0) :
    Moderate V W z d ((s - atVars V z p) / algebraMap k N c) := by
  intro U sc small b _ ub h
  obtain ⟨R,y,t,le,rat⟩ := C.charts U sc b ub h
  obtain ⟨q,f,g,e⟩ := local_sum R y t
  have n := (W.valuation.pos_iff.mpr nr).trans_le m
  have su : W.valuation ((s-q) / algebraMap k N c) < 1 := by
    rw [map_div₀,div_lt_iff₀ n,one_mul]
    exact e.trans_le m
  have l' : W.valuation (q-atVars V z p) ≤ W.valuation (algebraMap k N c) := by
    have o := W.valuation.map_sub (s-atVars V z p) (s-q)
    rw [sub_sub_sub_cancel_left] at o
    exact o.trans (max_le v.le (e.le.trans m))
  have q' : y ^ d * (q - atVars V z p) / algebraMap k N c ∈ W := by
    rw [← W.valuation_le_one_iff,map_div₀,div_le_iff₀ n,map_mul,map_pow,t.unit,one_pow,
      one_mul,one_mul]
    exact l'
  have fq : y ^ d * (q - atVars V z p) ∈ invariants ρ :=
    (invariants ρ).mul_mem ((invariants ρ).pow_mem (t.fixed t.denom) _)
      ((invariants ρ).sub_mem f (fixed_atVars C.gal _))
  have sub : y ^ d * (q - atVars V z p) ∈ integralRing R := by
    rw [mul_sub,mul_comm _ (atVars V z p)]
    exact Subring.sub_mem _ g (base_int (degree_bound t.denom t.scalars t.coords p l))
  have m' := int_le le (t.divide _ fq sub c q')
  have f' : y ^ d * ((s-atVars V z p) / algebraMap k N c) ∈ U := by
    have a := small _ (show W.valuation (y ^ d * ((s-q) / algebraMap k N c)) < 1 by
      rw [map_mul,map_pow,t.unit,one_pow,one_mul]
      exact su)
    rw [mul_div_assoc] at m'
    have j := U.toSubring.add_mem a m'
    rwa [← mul_add,← add_div,sub_add_sub_cancel] at j
  rw [← U.valuation_le_one_iff,map_mul,map_pow] at f'
  have ny : 0 < U.valuation y := U.valuation.pos_iff.mpr
    (W.valuation.ne_zero_iff.mp (t.unit.trans_ne one_ne_zero))
  apply le_of_mul_le_mul_left _ (pow_pos ny d)
  rw [← mul_pow]
  exact f'.trans (one_le_pow₀ rat)

variable [IsAlgClosed k] [Nonempty J] [Finite J] [Infinite (ResidueField V)]

omit [IsAlgClosed k] [Infinite (ResidueField V)] in
theorem approximate [Fintype G] {b : N} (h : b ∈ integralRing (poly (scalar V N) z))
    (cof : Cofinal W) {v : G → N} (bin : Binary v) (start : Near ρ W v x 1) :
    ∃ d : ℕ, ∀ r : N, r ≠ 0 → ∃ p : MvPolynomial J V, p.totalDegree ≤ d ∧
      W.valuation ((∑ g, ρ g b * v g) - atVars V z p) < W.valuation r := by
  obtain ⟨d,po⟩ := integral_degree h
  refine ⟨d,fun r n => ?_⟩
  obtain ⟨D,u,t,_⟩ := C.charts W C.gauss.spec 1 (map_one _).ge
    (fun j => (W.valuation_le_one_iff _).mpr (C.gauss.vars j) |>.trans (map_one _).ge)
  obtain ⟨s,f,w,_,e⟩ := C.local_sum h cof bin start n po t
  have aux (R y) (q : IntegralChart V W ρ z R y) :
      ∃ a ∈ invariants ρ, y ^ d * a ∈ integralRing R ∧ W.valuation (s-a) < W.valuation r := by
    obtain ⟨a,j,_,p,m⟩ := C.local_sum h cof bin start n po q
    refine ⟨a,j,p,?_⟩
    rw [Valuation.map_sub_swap] at e
    rw [← sub_add_sub_cancel _ (∑ g, ρ g b * v g) a]
    exact (W.valuation.map_add _ _).trans_lt (max_lt e m)
  obtain ⟨p,l,m⟩ := C.gauss.approximation (d := d) n w ((C.gal.fixed _).mp f)
    (fun p m a b c => C.moderate aux p m a b c n)
  refine ⟨p,l,?_⟩
  rw [← sub_add_sub_cancel _ s (atVars V z p)]
  exact (W.valuation.map_add _ _).trans_lt (max_lt e m)

variable [Finite G]

theorem no_split (cof : Cofinal V) {v : G → N} (b : Binary v)
    (h : Near ρ W v x 1) (g : G) : v g = v 1 := by
  let _ := Fintype.ofFinite G
  have := C.gal.algebraic
  apply b.constant (C.vertical.integral_separates C.gal C.ind C.gauss) _ g
  intro r m
  have bound : (∑ a, ρ a r * v a) ∈ bounded ρ W :=
    (bounded ρ W).sum_mem fun a _ => Subring.mul_mem _
      (bounded_stable a r (C.bounded_section m)) (b.bounded a)
  exact C.gauss.closed C.gal C.ind bound (C.approximate m (C.gauss.cofinal cof) b h)

theorem stable (cof : Cofinal V) : Stable ρ W.toSubring := by
  have := C.gal.algebraic
  intro g x m
  by_contra q
  obtain ⟨u,y,b,e,v,h⟩ := separate (C.gauss.scales C.gal.constants) m g q
  exact zero_ne_one (v.symm.trans ((C.no_split cof b h g).trans e))

end Covered

end CatLib.Frobenius.External.Companion.Specialization.Mixed
