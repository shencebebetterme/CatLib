/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:11:31 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicSplitting.Local

/-! # Local degrees in cyclotomic extensions

A local invariant of order dividing `d` vanishes after adjoining
the roots of unity of order `q^d − 1`, where q is the residue cardinal. -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicSplitting

open DiscreteUnits DiscreteModule IsLocalGalois Subgroup

/-- The order of q modulo qᵈ − 1 is exactly d. -/
lemma exponent_dvd {q d n : ℕ} (hq : 1 < q) (hd : 0 < d)
    (h : q ^ n ≡ 1 [MOD q^d - 1]) : d ∣ n := by
  have he : 1 ≡ q^d [MOD q^d - 1] :=
    (Nat.modEq_iff_dvd' (Nat.one_lt_pow hd.ne' hq).le).mpr dvd_rfl
  have hr : q^(n%d) ≡ 1 [MOD q^d - 1] := by
    have t := (he.pow (n/d)).mul_left (q^(n%d))
    rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at t
    exact t.trans h
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hn
  have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hn hq)) hr.symm.dvd'
  have hs := pow_lt_pow_right₀ hq (Nat.mod_lt n hd)
  exact hu.not_gt (Nat.sub_lt_sub_right (Nat.one_lt_pow hn hq).le hs)

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω]
  [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
  [L : IsLocalGalois Γ k A]

include L

/-- Frobenius acts on roots of unity of order prime to the residue
characteristic by raising them to q. Thus every subgroup fixing the
specified roots has index divisible by d. -/
lemma degree_dvd (U : OpenSubgroup Γ) [U.1.Normal]
    {d N : ℕ} [NeZero N] (hd : 0 < d)
    (hdN : residueCard k A ^ d - 1 ∣ N)
    (fixed : ∀ g ∈ U, cycCharMod Ω N g = 1) : d ∣ U.1.index := by
  let q := residueCard k A
  have hq : 1 < q := L.finite_residue.one_lt_card
  have : NeZero (q ^ d - 1) := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' hq)).ne'⟩
  have hunit : A (q ^ d - 1 : ℕ) = 1 := by
    rw [Nat.cast_sub (Nat.one_lt_pow hd.ne' hq).le, Nat.cast_pow, Nat.cast_one]
    apply (Valuation.map_sub_eq_of_lt_right _ _).trans (map_one _)
    rw [map_pow, map_one]
    exact pow_lt_one' (valuation_residueCard_lt_one (k := k)) hd.ne'
  obtain ⟨φ, hφ⟩ := L.frobenius_spec.1
  apply exponent_dvd hq hd
  apply ((hφ.pow U.1.index).mem_ker_cycCharMod_iff hunit).mp
  exact cycCharMod_eq_one_of_dvd hdN (fixed _ (U.1.pow_index_mem φ))

/-- Restriction multiplies the local invariant by the degree. -/
lemma local_split (U : OpenSubgroup Γ) [U.1.Normal]
    {d N : ℕ} [NeZero N] (hd : 0 < d)
    (hdN : residueCard k A ^ d - 1 ∣ N)
    (fixed : ∀ g ∈ U, cycCharMod Ω N g = 1)
    (α : (unitsModule Γ).H2) (kill : d • α = 0) :
    (unitsModule Γ).resH2 U.1 α = 0 := by
  obtain ⟨r, rfl⟩ := L.classOfInv_bijective.surjective α
  apply L.resH2_classOfInv_eq_zero U
  obtain ⟨m, hm⟩ := degree_dvd U hd hdN fixed
  rw [hm, mul_comm, mul_smul]
  have hr : d • r = 0 := L.classOfInv_bijective.injective (by
    rw [map_nsmul, map_zero, kill])
  rw [hr, smul_zero]

end CatLib.CyclotomicSplitting
