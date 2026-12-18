/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:43:00 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Reconstruction

/-! # Odd-primary components in the reconstruction theorem -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open Bicharacter
open scoped Classical ComplexConjugate
attribute [local instance] Bicharacter.refinementCount
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ) (τ σ : ℂ)
    [IsParameterPair χ τ] [IsParameterPair ψ σ]
local notation "N" => (Fintype.card A : ℂ)

def primary (A : Type*) [AddCommGroup A] [Fintype A] (p : ℕ) :=
  killed A (ordProj[p] (Fintype.card A))

theorem mem_primary {p : ℕ} (hp : p.Prime) (a : A) :
    a ∈ primary A p ↔ ∃ r : ℕ, p^r • a = 0 := by
  refine ⟨fun h => ⟨(Fintype.card A).factorization p,h⟩,?_⟩
  rintro ⟨r,h⟩
  obtain ⟨j,_,e⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero h)
  have u : p^j ∣ Fintype.card A := by rw [← e]; exact addOrderOf_dvd_card
  change ordProj[p] (Fintype.card A) • a = 0
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,e]
  exact (hp.pow_dvd_iff_dvd_ordProj Fintype.card_ne_zero).mp u

theorem Agree.odd_primary {χ : A → A → ℂˣ} {ψ : B → B → ℂˣ} {τ σ : ℂ}
    [IsParameterPair χ τ] [IsParameterPair ψ σ] (h : Agree χ ψ τ σ)
    {p : ℕ} (hp : p.Prime) (odd : Odd p) :
    Isometric (Bicharacter.restrict χ (primary A p)) (Bicharacter.restrict ψ (primary B p)) := by
  unfold primary
  rw [← h.card]
  exact h.odd_hall odd.pow ((hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl hp Fintype.card_ne_zero)).pow_left _)
    (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

end CatLib.TambaraYamagami.Lens
