/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:34:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReducedParameters
public import Mathlib.Algebra.MvPolynomial.Expand

/-! # Conjugating a valuation on root coordinates -/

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

theorem Gauss.power (g : Gauss V W z) {m : ℕ} (pos : 0 < m) : Gauss V W (z ^ m) := by
  have e (a) : atVars V (z ^ m) a = atVars V z (expand m a) := by
    induction a using MvPolynomial.induction_on with
    | C c => simp [atVars]
    | add u v a b => rw [map_add,map_add,map_add,a,b]
    | mul_X u i a =>
      rw [map_mul,map_mul,map_mul,a,expand_X,map_pow]
      simp [atVars]
  refine ⟨fun a => by rw [e]; exact g.integral _,fun a => ?_⟩
  rw [e,g.small,map_expand,map_eq_zero_iff _ (expand_injective pos)]

theorem act_vars (c : ∀ x : k, algebraMap k N x ∈ invariants ρ)
    (h : G) (a : MvPolynomial J V) :
    ρ h (atVars V z a) = atVars V (ρ h ∘ z) a := by
  have e : (ρ h).toRingHom.comp (scalar V N) = scalar V N :=
    RingHom.ext fun v => c v.val h
  exact (map_eval₂Hom (scalar V N) z (ρ h).toRingHom a).trans
    (by rw [e]; rfl)

variable {m : ℕ} (g : Gauss V W z) (pos : 0 < m)
    (c : ∀ x : k, algebraMap k N x ∈ invariants ρ)
    (fix : ∀ j, z j ^ m ∈ invariants ρ)

include pos g fix

theorem Gauss.conjugate (h : G) : Gauss V W (ρ h ∘ z) := by
  have e : (ρ h ∘ z) ^ m = z ^ m := by
    ext j
    simp only [Pi.pow_apply,comp_apply,← map_pow,fix j h]
  exact Gauss.roots (by rw [e]; exact g.power pos) pos

include c

theorem Gauss.propagate (h : G) (a : x ∈ fixedField k z) (s : W.valuation x < 1) :
    W.valuation (ρ h x) < 1 := by
  obtain ⟨u,v,n,e⟩ := g.fraction a ((W.valuation_le_one_iff _).mp s.le)
  have r := g.conjugate pos fix h
  have t : W.valuation (atVars V (ρ h ∘ z) v) = 1 :=
    ((W.valuation_le_one_iff _).mpr (r.integral v)).eq_of_not_lt (fun u =>
      n.not_lt ((g.small v).mpr ((r.small v).mp u)))
  have l := congrArg (ρ h) e
  rw [map_mul,act_vars c,act_vars c] at l
  rw [← mul_one (W.valuation (ρ h x)),← t,← map_mul,l,t,r.small,← g.small,← e,map_mul,n,mul_one]
  exact s

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
