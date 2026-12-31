/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:42:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundedPlace

/-! # Integral equations at a common place of the coefficient field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace BoundedPlace
open MvPolynomial Filter

variable {J : Type} {ℓ : ℕ} [Fact ℓ.Prime]

theorem of_monic (q : Polynomial (PadicAlgCl ℓ)) (m : q.Monic)
    (x : PadicAlgCl ℓ) (z : q.eval x = 0) (c : ∀ i, ‖q.coeff i‖ ≤ 1) : ‖x‖ ≤ 1 := by
  let V := (NormedField.valuation (K := PadicAlgCl ℓ)).integer
  have h : q ∈ Polynomial.lifts V.subtype :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun i => ⟨⟨_,c i⟩,rfl⟩
  obtain ⟨p,rfl⟩ := (Polynomial.mem_lifts q).mp h
  apply (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl ℓ))).isIntegral_iff_v_le_one.1
  exact ⟨p,Polynomial.monic_of_injective Subtype.val_injective m,
    (Polynomial.eval_map V.subtype x).symm.trans z⟩

theorem integral {j : MvPolynomial J ℚ →+* ℂ} {x : ℂ} (m : j.IsIntegralElem x) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [Fact ℓ.Prime], ∀ κ : ℂ ≃+* PadicAlgCl ℓ,
      (∀ i, ‖κ (j (X i))‖ ≤ 1) → ‖κ x‖ ≤ 1 := by
  obtain ⟨p,r,z⟩ := m
  filter_upwards [(eventually_all_finset p.support).mpr fun i _ => polynomial (p.coeff i)]
    with ℓ a t κ h
  let b := κ.toRingHom.comp j
  refine of_monic (p.map b) (r.map b) _ ?_ ?_
  · rw [Polynomial.eval_map]
    exact (p.hom_eval₂ j κ.toRingHom x).symm.trans (by rw [z,map_zero])
  intro i
  rw [Polynomial.coeff_map]
  by_cases d : i ∈ p.support
  · exact a i d b h
  rw [Polynomial.notMem_support_iff.mp d,map_zero,norm_zero]
  exact zero_le_one

/-- For all sufficiently large primes we can bound any fixed finite set
of complex numbers by one, with a place that can depend on the prime. -/
theorem eventually (S : Set ℂ) (s : S.Finite) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [Fact ℓ.Prime], ∃ κ : ℂ ≃+* PadicAlgCl ℓ, ∀ x ∈ S, ‖κ x‖ ≤ 1 := by
  let T := Algebra.adjoin ℚ S
  have : Algebra.FiniteType ℚ T := .adjoin_of_finite s
  obtain ⟨n,g,inj,alg⟩ := exists_integral_inj_algHom_of_fg ℚ T
  let j := T.val.toRingHom.comp g.toRingHom
  have i : Injective j := Subtype.val_injective.comp inj
  have h (x : ℂ) (m : x ∈ S) : j.IsIntegralElem x := by
    let y : T := ⟨x,Algebra.subset_adjoin m⟩
    obtain ⟨q,r,u⟩ := alg y
    exact ⟨q,r,(q.hom_eval₂ g.toRingHom T.val.toRingHom y).symm.trans (by rw [u,map_zero])⟩
  filter_upwards [(eventually_all_finite s).mpr fun x mx => integral (h x mx)] with ℓ a t
  obtain ⟨κ,c⟩ := embed j i ℓ
  exact ⟨κ,fun x m => a x m κ c⟩

theorem finite (S : Set ℂ) (s : S.Finite) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ), ∀ x ∈ S, ‖κ x‖ ≤ 1 := by
  obtain ⟨n,h⟩ := eventually_atTop.mp (eventually S s)
  obtain ⟨ℓ,d,b⟩ := Nat.exists_infinite_primes n
  have : Fact ℓ.Prime := ⟨b⟩
  exact ⟨ℓ,this,h ℓ d⟩

end BoundedPlace


end CatLib.Frobenius.Growth
