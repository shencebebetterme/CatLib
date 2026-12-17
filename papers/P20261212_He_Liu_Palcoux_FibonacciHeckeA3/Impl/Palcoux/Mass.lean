/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Support
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Residual weights of the two characters -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

namespace Modal
variable {L : Type*} [Fintype L] (d : Modal L)

def fiber (k : Kind) := Finset.univ.filter fun i => d.kind i = k
def count (k : Kind) := (d.fiber k).card
def phase (k : Kind) (n : ℕ) := ∑ i ∈ d.fiber k, d.t i ^ n

theorem fiber_iff (i : L) (k : Kind) : i ∈ d.fiber k ↔ d.kind i = k := by simp [fiber]

theorem fiber_sum {M : Type*} [AddCommMonoid M] (f : Kind → M) :
    (∑ i, f (d.kind i)) = ∑ k, d.count k • f k := by
  rw [← Finset.sum_fiberwise Finset.univ d.kind]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (Finset.sum_congr rfl (fun i hi => congrArg f (Finset.mem_filter.mp hi).2)).trans
    (Finset.sum_const _)

theorem fiber_sum_phase (f : Kind → ℂ) (n : ℕ) :
    (∑ i, f (d.kind i) * d.t i ^ n) = ∑ k, f k * d.phase k n := by
  rw [← Finset.sum_fiberwise Finset.univ d.kind]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [phase,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])

theorem primary_fiber (j : Fin 4) : d.fiber (j.castLE (by decide)) = {d.pick j} := by
  ext i
  rw [fiber_iff,Finset.mem_singleton]
  refine ⟨fun h => ?_,fun h => by rw [h,d.kind_pick]⟩
  by_cases hi : i ∈ d.extra
  · have e := d.extra_kind hi
    rw [h] at e
    exact False.elim ((show ∀ i : Fin 4, K.p (i.castLE (by decide)) ≠ 0 by decide) j e)
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ((not_not.mp fun hn => hi
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hn⟩)))
  rw [d.kind_pick] at h
  exact congrArg d.pick (Fin.ext (congrArg (fun x : Kind => x.val) h))

theorem primary_count : d.count 0 = 1 ∧ d.count 1 = 1 ∧ d.count 2 = 1 ∧ d.count 3 = 1 := by
  have h (j : Fin 4) : d.count (j.castLE (by decide)) = 1 := by
    rw [count,d.primary_fiber,Finset.card_singleton]
  exact ⟨h 0,h 1,h 2,h 3⟩

theorem upper_count : d.count 16 = 0 ∧ d.count 17 = 0 := by
  have hz (k : Kind) (hk : 16 ≤ k) : d.count k = 0 := by
    rw [count,Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      (d.kind_lt i).not_ge ((d.fiber_iff i k).mp hi ▸ hk)
  exact ⟨hz _ (by decide),hz _ (by decide)⟩

theorem y_count : d.count 4 = 1 := by
  obtain ⟨a,b,c,e⟩ := d.primary_count
  obtain ⟨f,g⟩ := d.upper_count
  have h := (d.fiber_sum (fun k => K.b k * K.c k)).symm
  simp only [← d.kb,← d.kc,d.beta_gamma] at h
  norm_num [Fin.sum_univ_succ,K.b,K.c,K.p,K.v,K.z,K.h,a,b,c,e,f,g,nsmul_eq_mul] at h
  omega

theorem fixed_kind {i : L} (hi : d.kind i ≤ 4) : d.t i = 1 := by
  rcases (show ∀ k : Kind, k ≤ 4 → K.p k ≠ 0 ∨ K.b k * K.c k ≠ 0 by decide +kernel)
    _ hi with h|h
  · exact d.fixed_t i (by rw [d.km]; exact h)
  · exact d.common i (by rw [d.kb,d.kc]; exact h)

theorem phase_primary (n : ℕ) :
    d.phase 0 n = 1 ∧ d.phase 1 n = 1 ∧ d.phase 2 n = 1 ∧ d.phase 3 n = 1 ∧ d.phase 4 n = 1 := by
  obtain ⟨a,b,c,e⟩ := d.primary_count
  have eq (k : Kind) (hk : k ≤ 4) (h : d.count k = 1) : d.phase k n = 1 := by
    have e (i) (hi : i ∈ d.fiber k) : d.t i ^ n = 1 := by
      rw [d.fixed_kind (i := i) (by rw [(d.fiber_iff _ _).mp hi]; exact hk),one_pow]
    rw [phase,Finset.sum_congr rfl e,Finset.sum_const,← count,h,one_smul]
  exact ⟨eq _ (by decide) a,eq _ (by decide) b,eq _ (by decide) c,eq _ (by decide) e,
    eq _ (by decide) d.y_count⟩

theorem phase_zero {k : Kind} (h : d.count k = 0) (n) : d.phase k n = 0 := by
  rw [phase,Finset.card_eq_zero.mp h,Finset.sum_empty]

def rest := Finset.univ.filter fun i => 4 < d.kind i

theorem primary_mass (g : L → ℂ)
    (f : Kind → ℂ) (hg : ∀ i, d.kind i ≤ 4 → g i = f (d.kind i)) :
    ∑ i, g i = f 0 + f 1 + f 2 + f 3 + f 4 + ∑ i ∈ d.rest, g i := by
  have eq (i) : g i = (if d.kind i ≤ 4 then f (d.kind i) else 0) +
      (if 4 < d.kind i then g i else 0) := by
    by_cases hi : d.kind i ≤ 4
    · simp [hi,hg i hi]
    simp [hi,lt_of_not_ge hi]
  conv_lhs => arg 2; ext i; rw [eq i]
  rw [Finset.sum_add_distrib,d.fiber_sum (fun k => if k ≤ 4 then f k else 0)]
  obtain ⟨a,b,c,e⟩ := d.primary_count
  norm_num [Fin.sum_univ_succ,a,b,c,e,d.y_count,rest,Finset.sum_filter]
  all_goals ring

theorem rest_beta : ∑ i ∈ d.rest, d.beta i ^ 2 = 4 := by
  have e := d.primary_mass (fun i => ((d.beta i ^ 2 : ℤ) : ℂ)) (fun k => ((K.b k ^ 2 : ℤ) : ℂ))
    (fun i _ => by rw [d.kb])
  rw [← Int.cast_sum,d.beta_norm,← Int.cast_sum] at e
  norm_num [K.b,K.p,K.v,K.z] at e
  exact_mod_cast (show ((∑ i ∈ d.rest, d.beta i ^ 2 : ℤ) : ℂ) = 4 by push_cast; linear_combination -e)

theorem rest_gamma : ∑ i ∈ d.rest, d.gamma i ^ 2 = 10 := by
  have e := d.primary_mass (fun i => ((d.gamma i ^ 2 : ℤ) : ℂ)) (fun k => ((K.c k ^ 2 : ℤ) : ℂ))
    (fun i _ => by rw [d.kc])
  rw [← Int.cast_sum,d.gamma_norm,← Int.cast_sum] at e
  norm_num [K.c,K.p,K.v,K.z,K.h] at e
  exact_mod_cast (show ((∑ i ∈ d.rest, d.gamma i ^ 2 : ℤ) : ℂ) = 10 by push_cast; linear_combination -e)

theorem rest_beta_twist : ∑ i ∈ d.rest, ((d.beta i ^ 2 : ℤ) : ℂ) * d.t i = 0 := by
  have e := d.primary_mass (f := fun k => (K.b k : ℂ)^2)
    (g := fun i => (d.beta i : ℂ) * d.beta i * d.t i)
    (fun i hi => by rw [d.kb,d.fixed_kind hi,mul_one,sq])
  rw [d.beta_twist] at e
  norm_num [K.b,K.p,K.v,K.z] at e
  simpa only [sq,Int.cast_mul] using e

theorem rest_gamma_twist : ∑ i ∈ d.rest, ((d.gamma i ^ 2 : ℤ) : ℂ) * d.t i = 0 := by
  have e := d.primary_mass (f := fun k => (K.c k : ℂ)^2)
    (g := fun i => (d.gamma i : ℂ) * d.gamma i * d.t i)
    (fun i hi => by rw [d.kc,d.fixed_kind hi,mul_one,sq])
  rw [d.gamma_twist] at e
  norm_num [K.c,K.p,K.v,K.z,K.h] at e
  simpa only [sq,Int.cast_mul] using e

end Modal
end Palcoux
end CatLib.MoritaClassification
