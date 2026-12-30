/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:39:40 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection
import Mathlib.FieldTheory.Galois.Profinite

/-! # One Frobenius exponent at all orders prime to p

Take a cluster point of the automorphisms on the prime-to-p parts of
the factorials. In the Krull topology every root has open stabilizer.
Only after obtaining a single automorphism of the algebraic numbers do
we extend it to the complex field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Filter Topology
set_option backward.isDefEq.respectTransparency false
local notation "A" => algebraicClosure ℚ ℂ

private theorem agree_near (g : A ≃ₐ[ℚ] A) (x : A) :
    ∀ᶠ f : A ≃ₐ[ℚ] A in 𝓝 g, f x = g x := by
  have op := stabilizer_isOpen_of_isIntegral (K := ℚ) x
  have e : g⁻¹ * g ∈ MulAction.stabilizer (A ≃ₐ[ℚ] A) x := by
    rw [inv_mul_cancel]; exact Subgroup.one_mem _
  filter_upwards [(op.preimage (continuous_const (y := g⁻¹) |>.mul continuous_id)).mem_nhds e]
    with f hf
  have a := MulAction.mem_stabilizer_iff.mp (show g⁻¹ * f ∈ MulAction.stabilizer _ x from hf)
  rw [AlgEquiv.smul_def,AlgEquiv.mul_apply] at a
  exact g.symm.injective (a.trans (g.symm_apply_apply x).symm)

theorem cyclotomic_frobenius {p : ℕ} (hp : p.Prime) :
    ∃ τ : ℂ ≃+* ℂ, ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ z : ℂ, z^n = 1 → τ z = z^p := by
  choose d m hm hd using fun n => Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero n)
    p hp.ne_one
  have pos (n : ℕ) : 0 < m n := Nat.pos_of_ne_zero fun e => hm n (e.symm ▸ dvd_zero p)
  choose σ hσ using fun n =>
    CyclotomicProjection.power_automorphism (pos n) (hp.coprime_iff_not_dvd.mpr (hm n)).symm
  obtain ⟨g,hg⟩ : ∃ g, MapClusterPt g atTop (fun n : ℕ => (σ n).restrictNormal A) :=
    exists_clusterPt_of_compactSpace _
  obtain ⟨τ,hτ⟩ := extend_algebraicNumbers_aut g.toRingEquiv
  refine ⟨τ,fun n hn e z hz => ?_⟩
  let x : A := ⟨z,mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one))⟩
  obtain ⟨l,hl,u⟩ := frequently_atTop.mp (hg.frequently (agree_near g x)) n
  have dvd : n ∣ p^(d l) * m l := (hd l) ▸ Nat.dvd_factorial hn hl
  obtain ⟨k,hk⟩ := ((hp.coprime_iff_not_dvd.mpr e).symm.pow_right (d l)).dvd_of_dvd_mul_left dvd
  change τ x.val = x.val ^ p
  rw [hτ]
  change (g x).val = z ^ p
  rw [← u]
  exact ((σ l).restrictNormal_commutes A x).trans (hσ l z (by rw [hk,pow_mul,hz,one_pow]))

end CatLib.Frobenius.External.Companion
