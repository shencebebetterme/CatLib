/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:30:09 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.PairExpansion

/-! # The support gap at the last two large primes -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {m N p : ℕ} {x w a b c : ℂ} {d : Fin p → ℂ}

theorem Sample.cost_formula (A : Sample N) (ma : a ∈ R N) (mb : b ∈ R N) (mc : c ∈ R N)
    (rc : conj c = c)
    (f : ∀ F : ℂ → ℝ, ∑ i, F (d i) = F a + F (conj a) + F b + F (conj b) + F c +
      ((p:ℝ)-5)*F 0) :
    ∑ i, ∑ j, A.mass (d i-d j) =
      2*(A.cost a b c + ((p:ℝ)-11)*(2*A.mass a + 2*A.mass b + A.mass c)) := by
  have row (z : ℂ) := f (fun t => A.mass (z-t))
  have ab := A.mass_conj (sub_mem ma mb)
  have ab' := A.mass_conj (sub_mem ma (conj_mem mb))
  have ac := A.mass_conj (sub_mem ma mc)
  have bc := A.mass_conj (sub_mem mb mc)
  rw [map_sub] at ab
  rw [map_sub,starRingEnd_self_apply] at ab'
  rw [map_sub,rc] at ac bc
  rw [f (fun z => ∑ j, A.mass (z-d j))]
  simp only [row,f A.mass,sub_self,sub_zero,zero_sub,A.mass_neg,A.mass_zero,A.mass_conj ma,A.mass_conj mb]
  rw [A.mass_sub_comm (conj a) a,A.mass_sub_comm (conj b) b,
    A.mass_sub_comm b a,A.mass_sub_comm b (conj a),
    A.mass_sub_comm (conj b) a,A.mass_sub_comm (conj b) (conj a),
    A.mass_sub_comm c a,A.mass_sub_comm c (conj a),A.mass_sub_comm c b,A.mass_sub_comm c (conj b),
    ab,ab',ac,bc]
  unfold cost
  ring

theorem Small.translate_re (small : Small x) (hm : 0 < m) (prime : p.Prime)
    (hd : ¬ p ∣ m) (hw : IsPrimitiveRoot w p)
    (ha : ∀ i, d i ∈ R m) (e : x = eval w d) (σ : Aut) (k : ℕ) (hk : k < p) (ok : k ≠ 0) :
    |(σ (wave (supportOf d) (fun i => w^i.val) d k)).re| ≤ 76/33 := by
  obtain ⟨τ,h⟩ := fresh_cover hm prime hd hw ha e k hk ok
  rw [wave_eval,← h]
  exact (Complex.abs_re_le_norm _).trans (small.bound (τ.trans σ))

theorem Small.support_gap (small : Small x) (hm : 0 < m) (prime : p.Prime)
    (hp : p = 11 ∨ p = 13) (hd : ¬ p ∣ m) (hx : x ∈ R (m*p)) (hw : IsPrimitiveRoot w p)
    (ha : ∀ i, d i ∈ R m) (e : x = eval w d) (A : Sample (m*p)) (mass : A.mass x < 23/6)
    (hi : (supportOf d).card ≤ 5) : x ∈ R m := by
  apply small.fresh hm prime (by omega) hd hw ha e
  by_contra! lo
  let u (i : Fin p) := w^i.val
  have root (i) : u i ^p = 1 := by unfold u; rw [pow_right_comm,hw.pow_eq_one,one_pow]
  have inj : Function.Injective u := fun i j h => Fin.ext (hw.pow_inj i.isLt j.isLt h)
  have paired : Harmonic.Paired (supportOf d) u d := fun i hi' =>
    partner (s := supportOf d) prime.pos root inj (b := d)
      (fun k hk ok => (small.translates hm prime hd hx hw ha e k hk (ok (by omega))).1)
      (by omega) hi' (mem_filter.mp hi').2
  obtain ⟨U,V,a,b,c,modes,ma,mb,mc,za,zb,rc,f,z⟩ :=
    paired.two prime (by omega) root inj A.pos (fun i => ring_mono (dvd_mul_right _ _) (ha i)) lo hi
  apply A.two_pairs hp modes ma mb mc za zb rc
  · have cost := A.cost_formula ma mb mc rc f
    rw [A.fresh hm prime dvd_rfl ha hd hw,← e] at cost
    have l : (11:ℝ) ≤ p := by exact_mod_cast (by omega : 11 ≤ p)
    have r := mul_lt_mul_of_pos_left mass (by linarith : 0 < 2*((p:ℝ)-1))
    linarith [mul_nonneg (sub_nonneg.mpr l)
      (show 0 ≤ 2*A.mass a + 2*A.mass b + A.mass c - 4 by
        linarith [A.one_le_mass ma za,A.one_le_mass mb zb,A.mass_nonneg c])]
  intro σ k hk ok
  rw [← z]
  exact small.translate_re hm prime hd hw ha e σ k hk ok

end CatLib.CyclotomicMean
