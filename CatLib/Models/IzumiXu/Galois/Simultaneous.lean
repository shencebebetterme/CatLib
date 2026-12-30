/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:17:18 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Permutation
import CatLib.Models.IzumiXu.Galois.Unitary
import CatLib.NumberTheory.QuadraticAutomorphism

/-! # Simultaneous conjugation of the two Izumi–Xu parameters

The primitive third root is shared by both rows. Their quadratic
discriminants are 21 and 48. The product 1008 is not a square, so
a single field automorphism can choose the two dimension roots independently.
-/

@[expose] public section
namespace CatLib.IzumiXu.Galois
set_option maxHeartbeats 900000

theorem common_phase (σ : ℂ ≃+* ℂ) :
    (coordinate .three σ).1 = (coordinate .six σ).1 := by
  have h : (pair .three (coordinate .three σ)).1 = (pair .six (coordinate .six σ)).1 := by
    rw [pair_coordinate,pair_coordinate]
    rfl
  cases u : (coordinate .three σ).1 <;> cases v : (coordinate .six σ).1 <;>
    simp [pair,u,v,omega_ne,Ne.symm omega_ne] at h ⊢

private theorem root_action (s : Branch) (σ : ℂ ≃+* ℂ) :
    σ (discriminantRoot s) =
      if (coordinate s σ).2 then -discriminantRoot s else discriminantRoot s := by
  have e : σ (d s) = (pair s (coordinate s σ)).2 :=
    congrArg Prod.snd (pair_coordinate s σ).symm
  rw [discriminantRoot,map_sub,map_mul,map_ofNat,map_natCast,e]
  cases u : (coordinate s σ).2 <;> simp [pair,u]
  ring

private theorem different_loops :
    ∃ σ : ℂ ≃+* ℂ, (coordinate .three σ).2 ≠ (coordinate .six σ).2 := by
  have sq : (discriminantRoot .three * discriminantRoot .six)^2 = ((1008 : ℤ) : ℂ) := by
    rw [mul_pow,discriminantRoot_sq,discriminantRoot_sq]
    norm_num [Branch.mult]
  obtain ⟨σ,h⟩ := exists_aut_of_nonsquare sq (by decide +kernel)
  refine ⟨σ,fun e => h ?_⟩
  rw [map_mul,root_action,root_action,e]
  split <;> simp

private theorem first_loop :
    ∃ σ : ℂ ≃+* ℂ, (coordinate .three σ).2 = true ∧ (coordinate .six σ).2 = false := by
  obtain ⟨σ,h⟩ := different_loops
  by_cases p : (coordinate .three σ).2 = true
  · exact ⟨σ,p,by cases e : (coordinate .six σ).2 <;> simp_all⟩
  let τ := automorphism .three (false,true)
  have g : (coordinate .three τ).2 = true := by simp [τ]
  by_cases q : (coordinate .six τ).2 = false
  · exact ⟨τ,g,q⟩
  have r : (coordinate .six σ).2 = true := by cases e : (coordinate .six σ).2 <;> simp_all
  refine ⟨σ.trans τ,?_⟩
  simp [coordinate_trans,translate_apply,g,p,q,r]

/-- The shared phase is the only compatibility condition on simultaneous
scalar specialization of the two families. -/
theorem simultaneous (b c : Bool × Bool) :
    (∃ σ, coordinate .three σ = b ∧ coordinate .six σ = c) ↔ b.1 = c.1 := by
  constructor
  · rintro ⟨σ,rfl,rfl⟩
    exact common_phase σ
  intro h
  obtain ⟨τ,p,q⟩ := first_loop
  have w : ∃ ρ, coordinate .three ρ = (false,true) ∧ coordinate .six ρ = (false,false) := by
    let u := FusionMultiplicity.Hilbert.conjugation (coordinate .six τ).1
    have e (s : Branch) : coordinate s u = ((coordinate .six τ).1,false) :=
      pair_injective s ((pair_coordinate s _).trans (parameter_conjugation s _))
    refine ⟨τ.trans u,?_⟩
    simp [coordinate_trans,translate_apply,common_phase,e,p,q]
  obtain ⟨ρ,g,f⟩ := w
  let v := automorphism .six c
  have a : coordinate .six v = c := coordinate_automorphism _ _
  have e : (coordinate .three v).1 = b.1 := (common_phase v).trans (by rw [a,h])
  by_cases t : (coordinate .three v).2 = b.2
  · exact ⟨v,Prod.ext e t,a⟩
  refine ⟨v.trans ρ,?_⟩
  have u : (!(coordinate .three v).2) = b.2 := by
    cases p : (coordinate .three v).2 <;> cases q : b.2 <;> simp_all
  simp [coordinate_trans,translate_apply,g,f,e,u,a]

end CatLib.IzumiXu.Galois
