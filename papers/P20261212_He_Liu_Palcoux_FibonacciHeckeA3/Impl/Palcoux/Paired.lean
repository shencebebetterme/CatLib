/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Frequencies
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.FifthLayer

/-! # Determining the inverse pair of fifth roots -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux.Modal
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {L : Type*} [Fintype L] (d : Modal L)

private theorem type89 (σ : ℂ ≃+* ℂ) {i j : L} (hi : d.kind i = 8)
    (h : σ (d.q i) = d.q j ∨ σ (d.q i) = -d.q j) : d.kind j = 8 ∨ d.kind j = 9 := by
  have k := d.counts.2.2.2
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (d.fiber 9).card by rw [← count,k]; decide)
  have hv' := (d.fiber_iff _ _).mp hv
  rcases gal_radical σ with keep|swap
  · have fix : σ (d.q i) = d.q i := by
      rw [d.q_kind,Q,map_div₀,map_add,map_mul,map_intCast,map_intCast,map_ofNat,keep]
    rw [fix] at h
    exact Or.inl ((d.same_kind (by rw [hi]; unfold Middle; decide) h).trans hi)
  · have neg : σ (d.q i) = -d.q v := by
      rw [d.q_kind,d.q_kind,hi,hv',Q,Q,map_div₀,map_add,map_mul,map_intCast,map_intCast,map_ofNat,swap]
      rw [show K.x 8 = -6 from rfl,show K.y 8 = 6 from rfl,
        show K.x 9 = 6 from rfl,show K.y 9 = 6 from rfl]
      simp only [Int.cast_neg,Int.cast_ofNat]
      ring
    rw [neg] at h
    right
    refine (d.same_kind (i := v) (j := j) (by rw [hv']; unfold Middle; decide) ?_).trans hv'
    rcases h with h|h
    · exact Or.inr (neg_eq_iff_eq_neg.mp h)
    · exact Or.inl (neg_injective h)

variable (z : ℂ) (prim : IsPrimitiveRoot z 60)
    (pairs : ∀ j : Fin 5, d.freq z 6 j = d.freq z 7 j ∧
      d.freq z 8 j = d.freq z 9 j ∧ d.freq z 6 j + d.freq z 8 j = 1)
include prim pairs

theorem reflect_freq (a : Fin 5) (pos : 0 < d.freq z 8 a) :
    0 < d.freq z 8 (Last.refl a) := by
  obtain ⟨σ,pow⟩ := CyclotomicProjection.power_automorphism (by decide : 0 < 5)
    (by decide : Nat.Coprime 5 2)
  obtain ⟨π,sg,tw⟩ := d.move σ.toRingEquiv
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  obtain ⟨fi,ti⟩ := Finset.mem_filter.mp hi
  have ki := (d.fiber_iff _ _).mp fi
  have ti' : d.t (π i) = z^(12*(Last.refl a).val) := by
    have act : σ.toRingEquiv (d.t i) = d.t i ^ 2 :=
      pow _ (d.fifth (by rw [ki]; unfold Middle; decide))
    rw [← tw,act,map_pow,act,ti,← pow_mul,← pow_mul]
    exact pow_eq_pow_of_modEq ((show ∀ k, 12*Fin.val k*(2*2) ≡ 12*(Last.refl k).val [MOD 60]
      by decide) a) prim.pow_eq_one
  have step (k) (h : d.kind (π i) = k) : 0 < d.freq z k (Last.refl a) :=
    Finset.card_pos.mpr ⟨π i,Finset.mem_filter.mpr ⟨(d.fiber_iff _ _).mpr h,ti'⟩⟩
  rcases d.type89 σ.toRingEquiv ki (sg i) with h|h
  · exact step _ h
  rw [(pairs _).2.1]
  exact step _ h

private theorem shape :
    (d.freq z 8 0 = 0 ∧ d.freq z 8 1 = 1 ∧ d.freq z 8 2 = 0 ∧
      d.freq z 8 3 = 0 ∧ d.freq z 8 4 = 1) ∨
    (d.freq z 8 0 = 0 ∧ d.freq z 8 1 = 0 ∧ d.freq z 8 2 = 1 ∧
      d.freq z 8 3 = 1 ∧ d.freq z 8 4 = 0) := by
  have h := (d.freq_count z prim (k := 8) (by unfold Middle; decide)).trans d.counts.2.2.1
  norm_num [Fin.sum_univ_succ] at h
  have a : 0 < d.freq z 8 1 → 0 < d.freq z 8 4 := d.reflect_freq z prim pairs 1
  have b : 0 < d.freq z 8 2 → 0 < d.freq z 8 3 := d.reflect_freq z prim pairs 2
  have c : 0 < d.freq z 8 3 → 0 < d.freq z 8 2 := d.reflect_freq z prim pairs 3
  have e : 0 < d.freq z 8 4 → 0 < d.freq z 8 1 := d.reflect_freq z prim pairs 4
  have u := (pairs 0).2.2
  omega

theorem paired :
    ∃ a : ℕ, (a = 12 ∨ a = 24) ∧
      (∀ n : ℕ, n = 1 ∨ n = 2 ∨ n = 3 →
        d.phase 6 n = d.phase 7 n ∧ d.phase 8 n = d.phase 9 n ∧
        d.phase 6 n + d.phase 8 n = 0 ∧ d.phase 8 n = z^(a*n) + z^((60-a)*n)) ∧
      (a = 24 → ∀ k : Kind, 6 ≤ k → k ≤ 9 → ∀ j : Fin 5,
        d.freq z k j = if k ≤ 7 then (if j=0 ∨ j=1 ∨ j=4 then 1 else 0)
        else (if j=2 ∨ j=3 then 1 else 0)) := by
  have phase (k : Kind) (hk : Middle k) (n : ℕ) : d.phase k n =
      ∑ j : Fin 5, (d.freq z k j : ℂ) * z^(12*j.val*n) := by
    simpa only [Modal.phase,← pow_mul] using d.freq_sum z prim hk (· ^ n)
  have a := phase 6 (by unfold Middle; decide)
  have b := phase 7 (by unfold Middle; decide)
  have c := phase 8 (by unfold Middle; decide)
  have e := phase 9 (by unfold Middle; decide)
  have common (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3) :
      d.phase 6 n = d.phase 7 n ∧ d.phase 8 n = d.phase 9 n ∧ d.phase 6 n + d.phase 8 n = 0 := by
    rw [a,b,c,e]
    refine ⟨Finset.sum_congr rfl (fun j _ => by rw [(pairs j).1]),
      Finset.sum_congr rfl (fun j _ => by rw [(pairs j).2.1]),?_⟩
    have root : IsPrimitiveRoot (z^12) 5 := prim.pow (by decide) rfl
    have cop : n.Coprime 5 := by rcases hn with rfl|rfl|rfl <;> decide
    rw [← Finset.sum_add_distrib]
    have h := (root.pow_of_coprime n cop).geom_sum_eq_zero (by decide)
    rw [← Fin.sum_univ_eq_sum_range] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [← add_mul,← Nat.cast_add,(pairs j).2.2,Nat.cast_one,one_mul,
        ← pow_mul,← pow_mul, Nat.mul_right_comm, Nat.mul_assoc]
  rcases d.shape z prim pairs with ⟨z0,z1,z2,z3,z4⟩|⟨z0,z1,z2,z3,z4⟩
  · refine ⟨12,Or.inl rfl,fun n hn => ?_,fun h => by contradiction⟩
    obtain ⟨x,y,w⟩ := common n hn
    exact ⟨x,y,w,by rw [c]; norm_num [Fin.sum_univ_succ,z0,z1,z2,z3,z4]⟩
  refine ⟨24,Or.inr rfl,fun n hn => ?_,?_⟩
  · obtain ⟨x,y,w⟩ := common n hn
    exact ⟨x,y,w,by rw [c]; norm_num [Fin.sum_univ_succ,z0,z1,z2,z3,z4]⟩
  intro _ k lo hi j
  have eq : d.freq z 8 j = if j=2 ∨ j=3 then 1 else 0 := by
    fin_cases j <;> norm_num [z0,z1,z2,z3,z4]
  obtain ⟨xx,yy,zz⟩ := pairs j
  have comp : d.freq z 6 j = if j=0 ∨ j=1 ∨ j=4 then 1 else 0 := by
    have ar : ∀ i : Fin 5, (if i=0 ∨ i=1 ∨ i=4 then 1 else 0) +
        (if i=2 ∨ i=3 then 1 else 0) = (1 : ℕ) := by decide
    rw [eq] at zz
    exact Nat.add_right_cancel (zz.trans (ar j).symm)
  rcases (show ∀ k : Kind, 6 ≤ k → k ≤ 9 → k=6 ∨ k=7 ∨ k=8 ∨ k=9 by decide) k lo hi with rfl|rfl|rfl|rfl <;>
    norm_num [← xx,← yy,eq,comp]

end CatLib.MoritaClassification.Palcoux.Modal
