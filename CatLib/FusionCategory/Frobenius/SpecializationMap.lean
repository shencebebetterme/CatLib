/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:55:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualPrimes
public import CatLib.FusionCategory.Frobenius.PrimeToKernel

/-! # Descent through a prime-to-q comparison

A continuous surjection preserving prime-to-q finite quotients suffices
at the source prime p. If the monodromy kills pro-q elements and p ≠ q,
continuous cocycles also vanish on these elements. Thus the infinitesimal
deformations descend together with the representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module groupCohomology Filter Topology Set

variable {P B V : Type} [Group P] [TopologicalSpace P] [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] {p : ℕ} [hp : Fact p.Prime] {q : ℕ}
  {κ : ℂ ≃+* PadicAlgCl p} {σ : Representation ℂ P V}

theorem Avoids.primary (h : Avoids κ q σ) (c : PlaceContinuous κ.toRingHom σ)
    (x : P) (hx : Primary q x) : σ x = 1 := by
  apply h x
  intro f
  simpa only [map_one] using! ((c f).tendsto 1).comp hx

theorem primary_cocycle_zero (hq : p.Coprime q)
    (b : cocycles₁ (Rep.of σ)) (c : PlaceContinuous κ.toRingHom (fun x => (b x : V)))
    (x : P) (hx : Primary q x) (triv : σ x = 1) : (b x : V) = 0 := by
  have pow (m : ℕ) : (b (x^m) : V) = m • (b x : V) := by
    induction m with
    | zero => rw [pow_zero,cocycles₁_map_one,zero_smul]
    | succ m ih =>
      rw [pow_succ',(mem_cocycles₁_iff b).mp b.2,ih]
      change σ x _ + b x = _
      rw [triv,End.one_apply,add_smul,one_smul]
  by_contra ne
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ ne
  have lim : Tendsto (fun n : ℕ => ‖κ (f (b (x^(q^n))))‖) atTop (𝓝 0) := by
    simpa only [cocycles₁_map_one,map_zero,norm_zero] using! (((c f).tendsto 1).comp hx).norm
  have eq (n : ℕ) : ‖κ (f (b (x^(q^n))))‖ = 1 := by
    rw [pow,map_nsmul,hf,nsmul_eq_mul,mul_one,map_natCast]
    simpa only [map_natCast] using (norm_algebraMap' (PadicAlgCl p) ((q^n : ℕ) : ℚ_[p])).trans
      (Padic.norm_natCast_eq_one_iff.mpr (hq.pow_right n))
  simp_rw [eq] at lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)

structure Comparison (q : ℕ) (s : P →* B) : Prop where
  prime : q.Prime
  cont : Continuous s
  onto : Function.Surjective s
  finite : RetainsPrimeTo q s

namespace Comparison

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]
  [T2Space B] {s : P →* B} (h : Comparison q s)

include h

omit [IsTopologicalGroup P] [TotallyDisconnectedSpace P] [T2Space P] in
theorem factor {u : P → V} (c : PlaceContinuous κ.toRingHom u)
    (e : ∀ x y, s x = s y → u x = u y) :
    ∃ v : B → V, PlaceContinuous κ.toRingHom v ∧ ∀ x, v (s x) = u x := by
  obtain ⟨j,hj⟩ := h.onto.hasRightInverse
  have res (x) : u (j (s x)) = u x := e _ _ (hj _)
  refine ⟨u ∘ j,fun f => ?_,res⟩
  apply (h.cont.isClosedMap.isQuotientMap h.cont h.onto).continuous_iff.mpr
  simpa only [Function.comp_def,res] using c f

theorem descend (c : PlaceContinuous κ.toRingHom σ)
    (kill : ∀ x, Primary q x → σ x = 1) :
    ∃ τ : Representation ℂ B V, PlaceContinuous κ.toRingHom τ ∧ pull τ s = σ := by
  have le : s.ker ≤ σ.ker := h.finite.ker_le h.prime σ.ker (c.closed_equal (.const 1)) kill
  obtain ⟨v,cv,ev⟩ := h.factor c (by
    intro x y e
    have m : σ (x*y⁻¹) = 1 := le (show x*y⁻¹ ∈ s.ker by
      rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel])
    rw [← div_eq_mul_inv] at m
    exact calc
      _ = σ (x/y*y) := by rw [div_mul_cancel]
      _ = σ y := by rw [map_mul,m,one_mul])
  let τ : Representation ℂ B V := {
    toFun := v
    map_one' := by simpa only [map_one] using ev 1
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := h.onto x
      obtain ⟨b,rfl⟩ := h.onto y
      rw [← map_mul,ev,ev,ev,map_mul] }
  exact ⟨τ,cv,MonoidHom.ext ev⟩

omit [IsTopologicalGroup P] [TotallyDisconnectedSpace P] [T2Space P] in
theorem cocycle_of_ker {α : Representation ℂ B V}
    (b : cocycles₁ (Rep.of (pull α s)))
    (cb : PlaceContinuous κ.toRingHom (fun x => (b x : V)))
    (le : s.ker ≤ TwistQuotient.kernel b) :
    ∃ a : cocycles₁ (Rep.of α), PlaceContinuous κ.toRingHom (fun y => (a y : V)) ∧
      ∀ x, a (s x) = b x := by
  obtain ⟨u,cu,e⟩ := h.factor cb (by
    intro x y eq
    obtain ⟨t,z⟩ := le (show x/y ∈ s.ker by rw [MonoidHom.mem_ker,map_div,eq,div_eq_mul_inv,mul_inv_cancel])
    rw [← div_mul_cancel x y,(mem_cocycles₁_iff b).mp b.2,t,End.one_apply,z,add_zero])
  refine ⟨⟨u,(mem_cocycles₁_iff _).mpr ?_⟩,cu,e⟩
  intro x y
  obtain ⟨g,rfl⟩ := h.onto x
  obtain ⟨k,rfl⟩ := h.onto y
  rw [← map_mul,e,e,e]
  exact (mem_cocycles₁_iff b).mp b.2 g k

theorem cocycle (hq : p.Coprime q) {α : Representation ℂ B V}
    (c : PlaceContinuous κ.toRingHom α) (kill : ∀ x, Primary q x → α (s x) = 1)
    (b : cocycles₁ (Rep.of (pull α s)))
    (cb : PlaceContinuous κ.toRingHom (fun x => (b x : V))) :
    ∃ a : cocycles₁ (Rep.of α), PlaceContinuous κ.toRingHom (fun y => (a y : V)) ∧
      ∀ x, a (s x) = b x := by
  have le : s.ker ≤ TwistQuotient.kernel b := by
    apply h.finite.ker_le h.prime
    · exact ((c.comp h.cont).closed_equal (.const 1)).inter (cb.closed_equal (.const 0))
    exact fun x hx => ⟨kill x hx,primary_cocycle_zero hq b cb x hx (kill x hx)⟩
  exact h.cocycle_of_ker b cb le

theorem continuousRigid (hq : p.Coprime q) {α : Representation ℂ B V}
    (c : PlaceContinuous κ.toRingHom α) (kill : ∀ x, Primary q x → α (s x) = 1)
    (rig : ContinuousRigid κ.toRingHom α) : ContinuousRigid κ.toRingHom (pull α s) := by
  intro b cb
  obtain ⟨a,ca,e⟩ := h.cocycle hq c kill b cb
  obtain ⟨v,hv⟩ := rig a ca
  exact ⟨v,fun x => (hv _).trans (e x)⟩

end Comparison
end CatLib.Frobenius.External.Companion
