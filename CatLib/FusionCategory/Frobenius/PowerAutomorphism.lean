/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:34:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AwayCompletion

/-! # Frobenius on the completed power quotient

A continuous automorphism taking every meridian to a conjugate of its
q-th power induces an automorphism of the power quotient when q is a
power of the avoided prime. The inverse follows by excluding q-torsion.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {P B : Type} [Group P] [Group B] [TopologicalSpace P] [TopologicalSpace B]
  {p d q r : ℕ} {s : P →* B} {D : Set P} {φ : P ≃ₜ* P}

theorem Away.no_torsion (h : Away p B) {x : B} (e : x^(p^d) = 1) : x = 1 := by
  apply h x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop d] with m hm
  obtain ⟨n,u⟩ := pow_dvd_pow p hm
  rw [u,pow_mul,e,one_pow]

/-- Arithmetic Frobenius on a marked geometric group. -/
def MeridianAction (φ : P ≃ₜ* P) (D : Set P) (q : ℕ) : Prop :=
  ∀ x ∈ D, ∃ b : P, φ x = b * x^q * b⁻¹

theorem MeridianAction.iterate (h : MeridianAction φ D q) (e : ℕ) :
    MeridianAction (frobeniusPower φ e) D (q^e) := by
  induction e with
  | zero =>
    intro x _
    exact ⟨1,by simp [frobeniusPower]⟩
  | succ e ih =>
    intro x hx
    obtain ⟨b,hb⟩ := h x hx
    obtain ⟨a,ha⟩ := ih x hx
    let f := frobeniusPower φ e
    refine ⟨f b*a,?_⟩
    change f (φ x) = _
    rw [hb,map_mul,map_mul,map_inv,map_pow,show f x = _ from ha,conj_pow,← pow_mul,pow_succ]
    group

variable [CompactSpace P] [T2Space B]

theorem PowerKernel.descend (h : PowerKernel s D r) (c : Continuous s)
    (u : Function.Surjective s) (a : Away p B) (f : MeridianAction φ D (p^d)) :
    ∃ ψ : B ≃ₜ* B, ∀ x, ψ (s x) = s (φ x) := by
  have factor (g : P ≃ₜ* P) (m : ∀ x ∈ D, s (g (x^r)) = 1) :
      ∃ t : B →* B, Continuous t ∧ ∀ x, t (s x) = s (g x) := by
    let v := s.comp g.toMulEquiv.toMonoidHom
    have cv : Continuous v := c.comp g.continuous
    have k : s.ker ≤ v.ker := by
      apply h.generate.trans
      apply closure_minimal _ (isClosed_eq cv continuous_const)
      apply Subgroup.normalClosure_le_normal (N := v.ker)
      rintro _ ⟨x,hx,rfl⟩
      exact m x hx
    let t := s.liftOfSurjective u ⟨v,k⟩
    have e (x) : t (s x) = s (g x) :=
      MonoidHom.liftOfRightInverse_comp_apply s _
        (Function.rightInverse_surjInv u) ⟨v,k⟩ x
    refine ⟨t,(c.isClosedMap.isQuotientMap c u).continuous_iff.mpr ?_,e⟩
    exact (funext e : t ∘ s = v).symm ▸ cv
  obtain ⟨t,ct,ht⟩ := factor φ (by
    intro x hx
    obtain ⟨b,hb⟩ := f x hx
    rw [map_pow,hb,conj_pow,← pow_mul,mul_comm,pow_mul,map_mul,map_mul,map_inv,map_pow,
      h.kill x hx,one_pow,mul_one,mul_inv_cancel])
  obtain ⟨v,cv,hv⟩ := factor φ.symm (by
    intro x hx
    obtain ⟨b,hb⟩ := f x hx
    have k := h.kill x hx
    have e : φ.symm (φ x ^ r) = x ^ r := by rw [map_pow,φ.symm_apply_apply]
    rw [← e,hb,conj_pow,← pow_mul,mul_comm,pow_mul,map_mul φ.symm,map_mul φ.symm,
      map_inv φ.symm,map_pow φ.symm,map_mul s,map_mul s,map_inv s,map_pow s] at k
    exact a.no_torsion (d := d) (by
      apply mul_left_cancel (a := s (φ.symm b))
      rw [mul_one]
      exact mul_inv_eq_one.mp k))
  have l : Function.LeftInverse v t := by
    intro y
    obtain ⟨x,rfl⟩ := u y
    rw [ht,hv,φ.symm_apply_apply]
  have w : Function.RightInverse v t := by
    intro y
    obtain ⟨x,rfl⟩ := u y
    rw [hv,ht,φ.apply_symm_apply]
  exact ⟨⟨⟨⟨t,v,l,w⟩,map_mul t⟩,ct,cv⟩,ht⟩

end CatLib.Frobenius.External.Companion
