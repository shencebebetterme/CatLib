/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:07:20 +08:00
-/
import AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part01

/-! # Recovering the total dimension of the local invariant spaces

The functional equation determines the reciprocal factors at omitted
places from signed multiplicities at z and q / conjugate(z). For a
pure system those local roots have norm at most one. Consequently
matching on the open curve determines the sum of the dimensions of
inertia invariants, weighted by the degrees of the omitted points.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open MultisetOfRthRoots LocalFactorRoots FormalCombinationPowerSums Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

structure LocalFactors : Prop where
  roots : LocalEigenvaluesNormLeOne
  symmetry : CompleteLFunctionSymmetry

namespace LocalFactors

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {l m d e : ℕ} [Fact l.Prime] [Fact m.Prime]
  {S : Finset (P ka K)}
  {A : Sat ka K (PadicAlgCl l)} {T : Sat ka K (PadicAlgCl m)}
  {σ : Gal K l d} {τ : Gal K m e}
  {io : PadicAlgCl l →+* ℂ} {jo : PadicAlgCl m →+* ℂ}

private theorem local_divisor (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (h : IsPureOffSet σ S A io) :
    ∃ Y : Sat ka K (PadicAlgCl l), ∃ B B' D : Multiset (PadicAlgCl l),
      (∀ v, σ.HasInertiaInvariantRoots v (Y v)) ∧
      A.IsPartialLFunction₄ (B2.sS S) B B' ∧
      D.card = ∑ v ∈ S, v.deg * (Y v).card ∧
      (∀ z ∈ D, z ≠ 0 ∧ ‖io z‖ ≤ 1) ∧
      ∀ z : ℂ, ‖z‖ < Nat.card ka →
        ct io B z + ct io B' ((Nat.card ka : ℝ)/star z) =
          ct io B' z + ct io D z + ct io B ((Nat.card ka : ℝ)/star z) := by
  obtain ⟨p,f,hB,eq⟩ := exists_bs_and_card_eq_pow hK hl
  obtain ⟨sq,k⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : PadicAlgCl l)
    (show 0 < 2 by decide)
  have a := facts.roots ka K l sq d hK hl k σ S A io h
  choose Y y using fun v => (a v).1
  obtain ⟨B,B',D,partialL,completeL,bound,w⟩ :=
    ct_add_ct_card_div_star_eq facts.symmetry hK hl k h y
  have nz (v) : 0 ∉ Y v := fun hv => ((a v).2 _ (y v).1 _ hv).1 rfl
  have openL : Sat.IsPartialLFunction₄ Y (B2.sS S) B B' := by
    refine ⟨partialL.1,fun n hn => ?_⟩
    refine (sn_congr_of_eq_outside (A' := A) (fun v hv => ?_) n).trans (partialL.2 n hn)
    exact (y v).2 _ (iv_and_eq_charpoly_roots_of_rt hB (h.2 v (mt mS.2 hv)).1).1 |>.symm
  have u := LocalFactorRoots.full hB eq S nz openL
  have E : D = LocalFactorRoots.DD S Y := by
    apply MultisetOfRthRoots.inj (fun e => (bound _ e).1 rfl) (nzD hB nz)
    intro n hn
    have r := (completeL.2 n hn).symm.trans (u.2 n hn)
    rw [psm_add_eq,psm_add_eq] at r
    exact add_left_cancel (sub_left_inj.mp r)
  refine ⟨Y,B,B',D,fun v => (y v).1,partialL,?_,bound,w⟩
  rw [E,LocalFactorRoots.DD,Multiset.card_sum]
  exact Finset.sum_congr rfl fun v _ => card_rootMultiset (d1 hB v)

private theorem compare_counts (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0)
    {B B' : Multiset (PadicAlgCl l)} {U U' : Multiset (PadicAlgCl m)}
    (a : A.IsPartialLFunction₄ (B2.sS S) B B')
    (t : T.IsPartialLFunction₄ (B2.sS S) U U')
    (eq : ∀ v ∉ S, (A v).map io = (T v).map jo) {z : ℂ} (hz : z ≠ 0) :
    ct io B' z + ct jo U z = ct jo U' z + ct io B z := by
  obtain ⟨p,f,hB,q⟩ := exists_bs_and_card_eq_pow hK hl
  have same (n : ℕ) (hn : 1 ≤ n) :
      io (psm B' n - psm B n) = jo (psm U' n - psm U n) := by
    have F := finite_places_deg_dvd₃ hB q hn
    rw [← a.2 n hn,← t.2 n hn,snf F,snf F,map_sum,map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [map_mul,map_mul,map_natCast,map_natCast,map_psm,map_psm,
      eq _ (mt mS.2 ((@Finset.mem_filter _ _ (_) _ _).mp hv).2)]
  have c := FormalCombinationPowerSums.inj
    (f := v (B'.map io) + v (U.map jo)) (g := v (U'.map jo) + v (B.map io))
    (fun n hn => by
      rw [map_add,map_add,ps,ps,ps,ps]
      have w := same n hn
      rw [map_sub,map_sub] at w
      exact sub_eq_sub_iff_add_eq_add.mp w) hz
  simp only [Finsupp.add_apply,v_ap] at c
  unfold ct
  exact_mod_cast c

theorem rank (facts : LocalFactors) (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0)
    (hm : (m : ka) ≠ 0) (a : IsPureOffSet σ S A io) (t : IsPureOffSet τ S T jo)
    (eq : ∀ v ∉ S, (A v).map io = (T v).map jo) :
    ∃ (Y : Sat ka K (PadicAlgCl l)) (Z : Sat ka K (PadicAlgCl m)),
      (∀ v, σ.HasInertiaInvariantRoots v (Y v)) ∧
      (∀ v, τ.HasInertiaInvariantRoots v (Z v)) ∧
      ∑ v ∈ S, v.deg * (Y v).card = ∑ v ∈ S, v.deg * (Z v).card := by
  obtain ⟨Y,B,B',D,b,r,u,c,f⟩ := facts.local_divisor hK hl a
  obtain ⟨Z,U,U',E,d,s,w,k,g⟩ := facts.local_divisor hK hm t
  have compare := fun {z} (h : z ≠ 0) => compare_counts hK hl r s eq h
  have hq := one_lt_card_constants (ka := ka)
  have same : D.map io = E.map jo := by
    ext z
    change ct io D z = ct jo E z
    by_cases z0 : z = 0
    · subst z
      exact (ct0 io (fun x hx => by
        rw [norm_zero]; exact norm_ne_zero_iff.mpr ((map_ne_zero io).mpr (c x hx).1))).trans
        (ct0 jo (fun x hx => by
          rw [norm_zero]; exact norm_ne_zero_iff.mpr ((map_ne_zero jo).mpr (k x hx).1))).symm
    by_cases h : ‖z‖ < Nat.card ka
    · have q0 : (Nat.card ka : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have j := compare z0
      have l := compare (div_ne_zero (show ((Nat.card ka : ℝ) : ℂ) ≠ 0 by simpa using q0)
        (star_ne_zero.mpr z0))
      have i := f z h
      have m := g z h
      omega
    exact (ct0 io fun x hx => ((c x hx).2.trans_lt (hq.trans_le (le_of_not_gt h))).ne).trans
      (ct0 jo fun x hx => ((k x hx).2.trans_lt (hq.trans_le (le_of_not_gt h))).ne).symm
  refine ⟨Y,Z,b,d,?_⟩
  rw [← u,← w,← Multiset.card_map io,same,Multiset.card_map]

end LocalFactors

end CatLib.Frobenius.Gln
