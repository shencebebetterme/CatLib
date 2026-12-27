/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:36:29 +08:00
-/
module

public import Mathlib.RingTheory.Filtration
public import Mathlib.Algebra.Ring.GeomSum

/-! # Finite-order linear maps in a congruence kernel
-/

@[expose] public section
noncomputable section
namespace Module.End
open Submodule
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : Module.End R M} {m : ℕ} {I : Ideal R}

/-- A finite-order map congruent to the identity is indistinguishable
from the identity to every order if the period is a unit. -/
theorem sub_mem_pow_smul_of_pow_eq_one (hf : f ^ m = 1) (hm : IsUnit (m : R))
    (h : ∀ x, f x - x ∈ (I • ⊤ : Submodule R M)) (x : M) (n : ℕ) :
    f x - x ∈ (I ^ n • ⊤ : Submodule R M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let J : Submodule R M := I ^ (n+1) • ⊤
    have step : ∀ y ∈ (I ^ n • ⊤ : Submodule R M), f y - y ∈ J := by
      intro y hy
      have hle : ⊤ ≤ (I • ⊤ : Submodule R M).comap (f - 1) := fun z _ => h z
      rw [show J = I ^ n • (I • ⊤ : Submodule R M) by
        unfold J; rw [pow_succ, Submodule.mul_smul]]
      exact Submodule.smul_comap_le_comap_smul (f - 1) _ (I^n)
        (smul_mono_right _ hle hy)
    let z := f x - x
    have fix (i : ℕ) : (f ^ i) z - z ∈ J := by
      induction i with
      | zero => simp
      | succ i hi =>
        have hmem := step ((f ^ i) z)
          (Submodule.smul_top_le_comap_smul_top (I^n) (f ^ i) ih)
        rw [pow_succ', Module.End.mul_apply]
        simpa only [sub_add_sub_cancel] using J.add_mem hmem hi
    have hsum : ∑ i ∈ Finset.range m, (f ^ i) z = 0 := by
      have he := LinearMap.congr_fun (geom_sum_mul f m) x
      rw [hf, sub_self, LinearMap.zero_apply, Module.End.mul_apply, LinearMap.sum_apply] at he
      exact he
    have hmem := J.sum_mem (t := Finset.range m) (fun i _ => fix i)
    rw [Finset.sum_sub_distrib, hsum, zero_sub, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul R] at hmem
    obtain ⟨a,ha⟩ := hm.exists_left_inv
    simpa only [smul_smul, ha, one_smul] using J.smul_mem a (J.neg_mem_iff.mp hmem)

/-- Pairing coordinates suffice even when the module is not finitely
generated. We use the Krull intersection theorem only on the coefficient ring. -/
theorem eq_one_of_finite_order_congruent [IsNoetherianRing R] [IsDomain R]
    (hI : I ≠ ⊤) (hf : f ^ m = 1) (hm : IsUnit (m : R))
    (h : ∀ x, f x - x ∈ (I • ⊤ : Submodule R M))
    (sep : ∀ x : M, x ≠ 0 → ∃ p : M →ₗ[R] R, p x ≠ 0) : f = 1 := by
  apply LinearMap.ext
  intro x
  change f x = x
  by_contra hx
  obtain ⟨p,hp⟩ := sep _ (sub_ne_zero.mpr hx)
  apply hp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain I hI]
  apply Ideal.mem_iInf.mpr
  intro n
  have hmem : p (f x - x) ∈ (I ^ n • ⊤ : Submodule R R) :=
    Submodule.smul_top_le_comap_smul_top (I ^ n) p
      (sub_mem_pow_smul_of_pow_eq_one hf hm h x n)
  rwa [show (I ^ n • ⊤ : Submodule R R) = I ^ n from Ideal.mul_top _] at hmem

end Module.End
