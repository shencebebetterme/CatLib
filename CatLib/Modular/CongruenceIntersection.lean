/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:28:10 +08:00
-/
module

public import CatLib.Modular.CongruenceDescent

/-! # Intersecting a congruence subgroup with Γ₁

The group-theoretic step in Bantay, *The kernel of the modular representation
and the Galois action in RCFT*, Theorem 3. Every element of `Γ₁(N)` reduces
to a power of the translation, and its exponent is the upper-right entry.
-/

@[expose] public section
namespace CatLib.CongruenceProjection
open CongruenceSubgroup
open scoped MatrixGroups

/-- For `g ∈ Γ₁(N)`, reduction modulo `N` gives `g ≡ T^b` where `b = g 0 1`. -/
theorem reduction_gammaOne {N : ℕ} [NeZero N] {g : SL(2,ℤ)} (hg : g ∈ Gamma1 N) :
    reduction N g = reduction N (ModularGroup.T ^ (g 0 1 : ZMod N).val) := by
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N g).mp hg
  rw [map_pow, reduction_translation, upper_pow, one_mul, ZMod.natCast_zmod_val]
  apply Subtype.ext
  ext i j
  rw [SL_reduction_mod_hom_val]
  fin_cases i <;> fin_cases j <;> simp [upper, ha, hd, hc]

/-- If `Γ(N) ≤ K` and `T^m ∈ K → N ∣ m`, then `K ⊓ Γ₁(N) = Γ(N)`. -/
theorem inf_gammaOne_eq_gamma {N : ℕ} [NeZero N] {K : Subgroup SL(2,ℤ)}
    (principal : Gamma N ≤ K) (order : ∀ m : ℕ, ModularGroup.T ^ m ∈ K → N ∣ m) :
    K ⊓ Gamma1 N = Gamma N := by
  apply le_antisymm
  · intro g hg
    obtain ⟨ker, one⟩ := Subgroup.mem_inf.mp hg
    let b := (g 0 1 : ZMod N)
    have lift : g⁻¹ * ModularGroup.T ^ b.val ∈ Gamma N := by
      change reduction N (g⁻¹ * ModularGroup.T ^ b.val) = 1
      rw [map_mul, map_inv, reduction_gammaOne one, inv_mul_cancel]
    have dvd := order b.val ((K.mul_mem_cancel_left (K.inv_mem ker)).mp (principal lift))
    have hb := (ZMod.natCast_eq_zero_iff b.val N).mpr dvd
    rw [ZMod.natCast_zmod_val] at hb
    obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N g).mp one
    exact Gamma_mem.mpr ⟨ha, hb, hc, hd⟩
  · apply le_inf principal
    intro g hg
    obtain ⟨ha, _, hc, hd⟩ := Gamma_mem.mp hg
    exact (Gamma1_mem N g).mpr ⟨ha, hd, hc⟩

end CatLib.CongruenceProjection
