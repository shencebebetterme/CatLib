/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Verlinde
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors

/-! # The four imaginary twists

The second indicator determines the full second moment on the
imaginary branch. Equality in the real-part bound forces every twist
there to square to minus one.
-/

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

theorem expand_phase (f : Kind → ℂ) (n : ℕ) :
    (∑ i, f (d.kind i) * d.t i ^ n) = f 0 + f 1 + f 2 + f 3 + f 4 +
      f 5 * d.phase 5 n + f 6 * d.phase 6 n + f 7 * d.phase 7 n +
      f 8 * d.phase 8 n + f 9 * d.phase 9 n + f 10 * d.phase 10 n + f 11 * d.phase 11 n := by
  obtain ⟨a,b,c,u,v⟩ := d.phase_primary n
  obtain ⟨p,q,r,s,t,w⟩ := d.empty_phases n
  rw [d.fiber_sum_phase]
  norm_num [Fin.sum_univ_succ,a,b,c,u,v,p,q,r,s,t,w]
  ring

def Q (k : Kind) : ℂ := (K.x k + K.y k * (2 * (φ : ℂ)-1))/60

theorem q_kind (i : L) : d.q i = Q (d.kind i) := by
  rw [Q,eq_div_iff (by norm_num : (60 : ℂ) ≠ 0),mul_comm,d.q_eq,d.kx,d.ky]

theorem imaginary_one : d.phase 5 1 = 0 := by
  have e := d.expand_phase (fun k => (K.b k : ℂ) * K.b k) 1
  simp only [pow_one,← d.kb,d.beta_twist] at e
  norm_num [K.b,K.p,K.v,K.z] at e
  linear_combination e

theorem beta_second : ∑ i, d.q i * (d.beta i : ℂ) * d.t i ^ 2 = 2 := by
  simp only [Data.beta,Data.m,Data.v,Data.z,Int.cast_sub,Int.cast_add,Int.cast_natCast,
    mul_sub,mul_add,sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,d.second]
  norm_num

theorem imaginary_two : d.phase 5 2 = -4 := by
  have e := d.expand_phase (fun k => Q k * K.b k) 2
  simp only [← d.q_kind,← d.kb,d.beta_second] at e
  norm_num [Q,K.x,K.y,K.b,K.c,K.p,K.h,K.v,K.z] at e
  linear_combination 4 * e

theorem imaginary_sq (i : L) (hi : i ∈ d.fiber 5) : d.t i ^ 2 = -1 := by
  have a : -d.t i ^ 2 = 1 := by
    apply weighted (d.fiber 5) (fun _ => 1) (fun j => - d.t j ^ 2)
      (fun _ _ => by decide) (fun j => by rw [norm_neg,norm_pow,d.t_norm,one_pow])
      _ i hi one_ne_zero
    simp only [Int.cast_one,one_mul,sub_neg_eq_add,Finset.sum_add_distrib,Finset.sum_const,
      nsmul_eq_mul,mul_one]
    change (d.count 5 : ℂ) + d.phase 5 2 = 0
    rw [d.imaginary_count,d.imaginary_two]
    norm_num
  exact neg_eq_iff_eq_neg.mp a

theorem imaginary_phases (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3) :
    d.phase 5 n = if n = 2 then -4 else 0 := by
  rcases hn with rfl | rfl | rfl
  · exact d.imaginary_one
  · exact d.imaginary_two
  have v (i) (hi : i ∈ d.fiber 5) : d.t i ^ 3 = -(d.t i ^ 1) := by
    rw [pow_succ,d.imaginary_sq _ hi,pow_one,neg_one_mul]
  rw [phase,Finset.sum_congr rfl v,Finset.sum_neg_distrib,← phase,d.imaginary_one]
  norm_num

theorem imaginary (z : ℂ) (prim : IsPrimitiveRoot z 60) :
    ∃ e : Fin 4 ≃ ↥(d.fiber 5), ∀ i, d.t (e i) = z ^ twistExponent ((Fin.natAdd 5 i).castLE (by decide)) := by
  let a := z^15
  have a2 : a^2 = -1 := by
    rw [show a^2 = z^30 by exact (pow_mul z 15 2).symm]
    have e : (z^30)^2 = (1 : ℂ)^2 := by rw [← pow_mul,one_pow]; exact prim.pow_eq_one
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
      (fun h => (by decide : ¬ 60 ∣ 30) ((prim.pow_eq_one_iff_dvd _).mp h))
  have neg : z^45 = -a := by
    rw [show z^45 = a^2 * a by unfold a; rw [← pow_mul,← pow_add],a2,neg_one_mul]
  let f := fun i : Fin 4 => z ^ twistExponent ((Fin.natAdd 5 i).castLE (by decide))
  let g := fun i : ↥(d.fiber 5) => d.t i
  have test (p : ℂ → ℂ) : ∑ i, p (g i) = ∑ j, p (f j) := by
    let l := (p a + p (-a))/2
    let r := a*(p (-a)-p a)/2
    have eq (i) : p (g i) = l + r * g i := by
      have h := d.imaginary_sq i i.property
      change g i ^ 2 = -1 at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans a2.symm) with v|v
      · rw [v]; unfold l r; linear_combination (p a - p (-a))/2 * a2
      rw [v]; unfold l r; linear_combination (p (-a) - p a)/2 * a2
    have ss : ∑ i, g i = 0 := by
      rw [show (∑ i, g i) = ∑ j ∈ d.fiber 5, d.t j ^ 1 by simp [g,Finset.sum_attach]]
      exact d.imaginary_one
    rw [Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_add_distrib,← Finset.mul_sum,ss]
    have card : Fintype.card ↥(d.fiber 5) = 4 := (Fintype.card_coe _).trans d.imaginary_count
    have vf : ∀ i : Fin 4, f i = ![a,a,-a,-a] i := by
      intro i
      fin_cases i <;> first | rfl | exact neg
    rw [Finset.sum_const,Finset.card_univ,card]
    norm_num [vf,Fin.sum_univ_succ,l,nsmul_eq_mul]
    ring
  have eq (x : ℂ) : Fintype.card {i // f i = x} = Fintype.card {j // g j = x} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have h := test (fun y => if y = x then 1 else 0)
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h.symm
  let E (x : ℂ) := Fintype.equivOfCardEq (eq x)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g)),fun i => ?_⟩
  exact (E (f i) ⟨i,rfl⟩).property

end Modal
end Palcoux
end CatLib.MoritaClassification
