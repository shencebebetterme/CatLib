/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:37:54 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.ShortSupport

/-! # Pairwise distances for a support of size six -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {N : ℕ} {a b c : ℂ} {d : Fin 11 → ℂ}
namespace Sample
variable (A : Sample N)

def edge (a b : ℂ) := A.mass (a-conj a) + A.mass (b-conj b) +
  4*A.mass (a-b) + 4*A.mass (a-conj b)

theorem edge_comm (ma : a ∈ R N) (mb : b ∈ R N) : A.edge b a = A.edge a b := by
  have e := A.mass_conj (sub_mem mb (conj_mem ma))
  rw [map_sub,starRingEnd_self_apply,A.mass_sub_comm (conj b)] at e
  unfold edge
  rw [A.mass_sub_comm b a,← e,add_comm (A.mass (b-conj b))]

theorem edge_nonneg (a b : ℂ) : 0 ≤ A.edge a b := by
  unfold edge
  linarith [A.mass_nonneg (a-conj a),A.mass_nonneg (b-conj b),
    A.mass_nonneg (a-b),A.mass_nonneg (a-conj b)]

theorem edge_mixed (ma : a ∈ R N) (mb : b ∈ R N) (na : conj a ≠ a) (rb : conj b = b) :
    9 ≤ A.edge a b := by
  have ne : a ≠ b := by rintro rfl; contradiction
  unfold edge
  rw [rb]
  linarith [A.mass_nonneg (b-b),A.one_le_mass (sub_mem ma (conj_mem ma)) (sub_ne_zero.mpr na.symm),
    A.one_le_mass (sub_mem ma mb) (sub_ne_zero.mpr ne)]

theorem edge_large (ma : a ∈ R N) (mb : b ∈ R N) (na : conj a ≠ a) :
    6 ≤ A.edge a b := by
  by_cases rb : conj b = b
  · linarith [A.edge_mixed ma mb na rb]
  have la := A.one_le_mass (sub_mem ma (conj_mem ma)) (sub_ne_zero.mpr na.symm)
  have lb := A.one_le_mass (sub_mem mb (conj_mem mb)) (sub_ne_zero.mpr (Ne.symm rb))
  unfold edge
  by_cases e : a = b
  · rw [e]
    linarith [A.mass_nonneg (b-b)]
  linarith [A.one_le_mass (sub_mem ma mb) (sub_ne_zero.mpr e),A.mass_nonneg (a-conj b)]

theorem edge_real (ma : a ∈ R N) (mb : b ∈ R N) (mc : c ∈ R N)
    (h : A.edge a b + A.edge b c + A.edge c a < 18) : conj a = a := by
  by_contra ne
  have l := A.edge_large ma mb ne
  have r := A.edge_large ma mc ne
  rw [A.edge_comm ma mc] at h
  by_cases rb : conj b = b
  · by_cases rc : conj c = c
    · linarith [A.edge_mixed ma mb ne rb,A.edge_mixed ma mc ne rc,A.edge_nonneg b c]
    linarith [A.edge_large mc mb rc,A.edge_comm mb mc]
  linarith [A.edge_large mb mc rb]

theorem edge_eq (ua : IsOfFinOrder a) (ub : IsOfFinOrder b)
    (ra : conj a = a) (rb : conj b = b) (h : A.edge a b < 18) : a = b := by
  by_contra ne
  have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp ((square_fixed ra (unit_norm ua)).trans
    (square_fixed rb (unit_norm ub)).symm)).resolve_left ne
  have four : A.mass (a-b) = 4 := by
    apply A.mass_value
    intro σ
    rw [neg,show -b-b = -(2*b) by ring,map_neg,map_mul,map_ofNat,norm_neg,norm_mul,
      torsion_norm ub σ]
    norm_num
  unfold edge at h
  rw [ra,rb,sub_self,sub_self,A.mass_zero,four] at h
  linarith

theorem three_edges (ma : a ∈ R N) (mb : b ∈ R N) (mc : c ∈ R N)
    (f : ∀ F : ℂ → ℝ, ∑ i ∈ supportOf d, F (d i) =
      F a + F (conj a) + F b + F (conj b) + F c + F (conj c)) :
    A.energy d = A.edge a b + A.edge b c + A.edge c a := by
  have row (z : ℂ) := f (fun t => A.mass (z-t))
  have pair {x y : ℂ} (mx : x ∈ R N) (my : y ∈ R N) :
      A.mass (conj x-conj y) = A.mass (x-y) ∧ A.mass (conj x-y) = A.mass (x-conj y) := by
    constructor
    · rw [← map_sub,A.mass_conj (sub_mem mx my)]
    simpa only [map_sub,starRingEnd_self_apply] using A.mass_conj (sub_mem mx (conj_mem my))
  rw [energy,f (fun z => ∑ j ∈ supportOf d, A.mass (z-d j))]
  simp only [row,sub_self,A.mass_zero]
  rw [A.mass_sub_comm (conj a) a,A.mass_sub_comm (conj b) b,A.mass_sub_comm (conj c) c,
    A.mass_sub_comm b a,A.mass_sub_comm b (conj a),A.mass_sub_comm (conj b) a,
    A.mass_sub_comm (conj b) (conj a),A.mass_sub_comm c b,A.mass_sub_comm c (conj b),
    A.mass_sub_comm (conj c) b,A.mass_sub_comm (conj c) (conj b),A.mass_sub_comm a c,
    A.mass_sub_comm a (conj c),A.mass_sub_comm (conj a) c,A.mass_sub_comm (conj a) (conj c),
    (pair ma mb).1,(pair ma mb).2,(pair mb mc).1,(pair mb mc).2,(pair mc ma).1,(pair mc ma).2]
  unfold edge
  ring

end Sample


theorem Sample.three_pairs (A : Sample N) {u : Fin 11 → ℂ}
    (root : ∀ i, u i ^ 11 = 1) (inj : Function.Injective u)
    (paired : Harmonic.Paired (supportOf d) u d) (mem : ∀ i, d i ∈ R N)
    (card : (supportOf d).card = 6) (low : ∑ i, A.mass (d i) < 7) (h : A.energy d < 18) :
    ∃ i ∈ supportOf d, ∀ j ∈ supportOf d, d j = d i := by
  have prime : Nat.Prime 11 := by decide
  obtain ⟨i,hi,_,_,t,_,_,_,ts,_,_,ct,pt,f,_⟩ :=
    paired.peel prime (by decide) root inj A.pos mem (by omega)
  obtain ⟨j,hj,_,_,r,_,_,_,rt,_,_,cr,pr,g,_⟩ :=
    pt.peel prime (by decide) root inj A.pos mem (by omega)
  obtain ⟨l,hl,_,_,s,_,_,_,_,_,_,cs,_,y,_⟩ :=
    pr.peel prime (by decide) root inj A.pos mem (by omega)
  have sums (F : ℂ → ℝ) : ∑ v ∈ supportOf d, F (d v) = F (d i) + F (conj (d i)) +
      F (d j) + F (conj (d j)) + F (d l) + F (conj (d l)) := by
    rw [f,g,y,card_eq_zero.mp (show s.card = 0 by omega),sum_empty]
    ring
  rw [A.three_edges (mem i) (mem j) (mem l) sums] at h
  have ri := A.edge_real (mem i) (mem j) (mem l) h
  have rj := A.edge_real (mem j) (mem l) (mem i) (by linarith)
  have rl := A.edge_real (mem l) (mem i) (mem j) (by linarith)
  have tot := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ (supportOf d))
    (fun _ _ _ => A.mass_nonneg _)) low
  rw [sums,ri,rj,rl] at tot
  have zi := (mem_filter.mp hi).2
  have zj := (mem_filter.mp (ts hj)).2
  have zl := (mem_filter.mp (ts (rt hl))).2
  have li := A.one_le_mass (mem i) zi
  have lj := A.one_le_mass (mem j) zj
  have ll := A.one_le_mass (mem l) zl
  have ui := A.torsion_of_mass_lt A.pos dvd_rfl (mem i) zi (by linarith)
  have uj := A.torsion_of_mass_lt A.pos dvd_rfl (mem j) zj (by linarith)
  have ul := A.torsion_of_mass_lt A.pos dvd_rfl (mem l) zl (by linarith)
  have ij := A.edge_eq ui uj ri rj (by linarith [A.edge_nonneg (d j) (d l),A.edge_nonneg (d l) (d i)])
  have li' := A.edge_eq ul ui rl ri (by linarith [A.edge_nonneg (d i) (d j),A.edge_nonneg (d j) (d l)])
  refine ⟨i,hi,fun v hv => ?_⟩
  let F (z : ℂ) : ℝ := if z = d i then 0 else 1
  have z := sums F
  rw [ri,rj,rl,← ij,li'] at z
  simp only [F,ite_true,add_zero] at z
  by_contra ne
  have le := single_le_sum (f := fun w => F (d w)) (fun w _ => by
    unfold F; split <;> norm_num) hv
  rw [show F (d v) = 1 from ite_eq_right ne,z] at le
  norm_num at le

end CatLib.CyclotomicMean
