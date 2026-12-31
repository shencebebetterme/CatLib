/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:00:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ClosedOrbits
public import CatLib.FusionCategory.Frobenius.IntegralPieces

/-! # Linear independence of conjugates on the normalized affine chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

open IsLocalRing

variable {u : G → N}

omit [Algebra k N] in
theorem Binary.fixed (b : Binary u) (g : G) : u g ∈ invariants ρ := by
  rcases b g with e|e
  · rw [e]; exact Subring.zero_mem _
  rw [e]; exact Subring.one_mem _

omit [Algebra k N] in
theorem Binary.bounded (b : Binary u) (g : G) : u g ∈ Mixed.bounded ρ W := by
  rcases b g with e|e
  · rw [e]; exact Subring.zero_mem _
  rw [e]; exact Subring.one_mem _

variable [Fintype G]

omit [Algebra k N] in
theorem Binary.constant (b : Binary u) (inj : ∀ g h, (∀ x ∈ D, ρ g x = ρ h x) → g = h)
    (f : ∀ x ∈ D, (∑ g, ρ g x * u g) ∈ invariants ρ) (t : G) : u t = u 1 := by
  let v (g : G) : D →* N := ((ρ g).toRingHom.comp D.subtype).toMonoidHom
  have i : Injective v := fun g h e => inj g h fun x m => DFunLike.congr_fun e ⟨x,m⟩
  have l := (linearIndependent_monoidHom D N).comp v i
  suffices ∀ g, u (t*g) = u g by simpa using this 1
  apply (Fintype.linearIndependent_iffₛ.mp l)
  funext x
  simp only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ g, u (t*g) * ρ g x.val) = ∑ g, u g * ρ g x.val
  apply (ρ t).injective
  rw [map_sum]
  have r : (∑ g, u g * ρ g x.val) = ∑ g, ρ g x.val * u g :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [r,f _ x.2 t]
  exact Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => by
    rw [map_mul,b.fixed _ t,← RingAut.mul_apply,← map_mul,mul_comm]; rfl

theorem Distinct.integral_separates (v : Distinct ρ W)
    (gal : Over ρ (fixedField k z)) (ind : AlgebraicIndependent k z) (q : Gauss V W z)
    (g h : G) (e : ∀ x ∈ integralRing (poly (scalar V N) z), ρ g x = ρ h x) : g = h := by
  by_contra n
  obtain ⟨x,m,t⟩ := v.pair n
  obtain ⟨a,s,b⟩ := clear_bounded gal ind q le_rfl m
  have l := e _ b
  rw [map_mul,map_mul,fixed_atVars gal _ g,fixed_atVars gal _ h] at l
  have z := mul_left_cancel₀ (W.valuation.ne_zero_iff.mp (s.trans_ne one_ne_zero)) l
  rw [z,sub_self,map_zero] at t
  exact zero_ne_one t

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
