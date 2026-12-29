/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:58 +08:00
-/
module

public import CatLib.Classification.RankTwo.Modular.Abstract
public import CatLib.Classification.RankTwo.Modular.Realization
public import CatLib.Modular.JointRealization

/-! # Complete rank-two tests on raw S and T

The two polynomial equations for the vacuum row and the diagonal
characterize the abstract data. The only further restriction for
simultaneous realization is that the coefficient be at most one.
-/

@[expose] public section
noncomputable section
namespace CatLib

namespace RankTwo
variable (n : ℕ) (d z : ℂ) (hd : d ^ 2 = 1 + n * d) (hz : z ^ 2 + n * d * z + 1 = 0)

theorem abstractDatum_realizable_iff :
    (abstractDatum n d z hd hz).IsRealizable ↔ n ≤ 1 := by
  let D := abstractDatum n d z hd hz
  have hx : (1 : Fin 2) ≠ D.vacuum := by change (1 : Fin 2) ≠ 0; decide
  rw [D.rankTwo_realizable_iff_coeff (by decide) hx, abstractDatum_coeff]
  change (n : ℤ) = 0 ∨ (n : ℤ) = 1 ↔ n ≤ 1
  omega

/-- Every forbidden multiplicity occurs in a full abstract datum. -/
theorem nonrealizable_of_multiplicity (hn : 2 ≤ n) :
    ∃ D : ModularDatum ℂ (Fin 2), D.vacuum = 0 ∧
      (∀ i j k, D.based.coeff i j k = (table n i j k : ℤ)) ∧ ¬ D.IsRealizable := by
  obtain ⟨a,b,ha,hb⟩ := exists_parameters ℂ n
  exact ⟨abstractDatum n a b ha hb, rfl, abstractDatum_coeff n a b ha hb,
    mt (abstractDatum_realizable_iff n a b ha hb).mp (by omega)⟩

end RankTwo

namespace ModularDatum
open RankTwo

section Labeled
variable {I : Type*} [Fintype I] [DecidableEq I]
    (D : ModularDatum ℂ I) (e : Fin 2 ≃ I) (hu : e 0 = D.vacuum)
local notation "d" => D.S (e 0) (e 1)
local notation "z" => (D.T (e 1) : ℂ)
local notation "m" => D.based.coeff (e 1) (e 1) (e 1)

include hu in
/-- Simultaneous normal form with the actual multiplicity. -/
theorem rankTwo_parameters :
    (∀ i j, D.S (e i) (e j) = !![1,d;d,-1] i j) ∧ (D.T (e 0) : ℂ) = 1 ∧
    d ^ 2 = 1 + (Int.toNat m : ℂ) * d ∧ z ^ 2 + (d ^ 2 - 1) * z + 1 = 0 := by
  have hx : e 1 ≠ D.vacuum := by rw [← hu]; exact e.injective.ne (by decide)
  have hr : Fintype.card I = 2 := (Fintype.card_congr e).symm.trans (by decide)
  have hd := D.rankTwo_dimension hr hx
  have hz := D.rankTwo_twist hr hx
  rw [← hu] at hd
  rw [← hu, Units.val_inv_eq_inv_val] at hz
  refine ⟨?_, by rw [hu, D.T_vacuum, Units.val_one], ?_, ?_⟩
  · have hh := D.rankTwo_diagonal hr hx
    intro i j
    fin_cases i <;> fin_cases j
    · exact hu.symm ▸ D.dim_vacuum
    · rfl
    · exact D.symmetric.apply _ _
    · exact hh
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg (show 0 ≤ m from D.based.mul_nonneg _ _ _)]
    exact hd
  · field_simp [(D.T (e 1)).ne_zero] at hz
    linear_combination hz + z * hd

end Labeled

variable {I : Type*} {S : Matrix I I ℂ} {T : I → ℂ} (e : Fin 2 ≃ I)
local notation "d" => S (e 0) (e 1)
local notation "z" => T (e 1)

/-- The raw matrices form a modular datum precisely when their entries
have the displayed shape and the vacuum row solves a rank-two fusion
equation with nonnegative integral coefficient. -/
theorem rankTwo_abstract_iff [Fintype I] [DecidableEq I] :
    (∃ D : ModularDatum ℂ I, D.vacuum = e 0 ∧ D.S = S ∧ ∀ i, (D.T i : ℂ) = T i) ↔
    (∀ i j, S (e i) (e j) = !![1,d;d,-1] i j) ∧ T (e 0) = 1 ∧
      (∃ n : ℕ, d ^ 2 = 1 + n * d) ∧ z ^ 2 + (d ^ 2 - 1) * z + 1 = 0 := by
  constructor
  · rintro ⟨D,hu,rfl,hT⟩
    rw [← funext hT]
    obtain ⟨hs,ht,hd,hz⟩ := D.rankTwo_parameters e hu.symm
    exact ⟨hs,ht,⟨_,hd⟩,hz⟩
  · rintro ⟨hs,ht,⟨n,hd⟩,hz⟩
    have hz' : z ^ 2 + n * d * z + 1 = 0 := by linear_combination hz - z * hd
    let D := abstractDatum n d z hd hz'
    refine ⟨D.reindex e.symm, rfl, ?_, ?_⟩
    · ext i j
      obtain ⟨p,rfl⟩ := e.surjective i
      obtain ⟨q,rfl⟩ := e.surjective j
      rw [reindex_S, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (hs p q).symm
    · intro i
      obtain ⟨p,rfl⟩ := e.surjective i
      rw [reindex_T, Equiv.symm_apply_apply]
      fin_cases p
      · exact ht.symm
      · rfl

/-- Numeric shape of a realizable pair on the ordered labels of rank two. -/
def RankTwoEntries (f : Fin 2 ≃ I) (A : Matrix I I ℂ) (B : I → ℂ) : Prop :=
  let δ := A (f 0) (f 1)
  (∀ i j, A (f i) (f j) = !![1,δ;δ,-1] i j) ∧ B (f 0) = 1 ∧
    (δ ^ 2 = 1 ∨ δ ^ 2 = 1 + δ) ∧ B (f 1) ^ 2 + (δ ^ 2 - 1) * B (f 1) + 1 = 0

/-- Complete simultaneous test, with no hypotheses on the proposed
matrices or on the choice of nontrivial dimension. -/
theorem jointRealizable_rankTwo_iff :
    JointRealizable (e 0) S T ↔
    RankTwoEntries e S T := by
  classical
  let := Fintype.ofEquiv (Fin 2) e
  have hr : Fintype.card I = 2 := (Fintype.card_congr e).symm.trans (by decide)
  have hx : e 1 ≠ e 0 := e.injective.ne (by decide)
  unfold RankTwoEntries
  dsimp only
  rw [jointRealizable_iff]
  constructor
  · rintro ⟨D,hu,rfl,hT,h⟩
    rw [← funext hT]
    obtain ⟨hs,ht,_,hz⟩ := D.rankTwo_parameters e hu.symm
    refine ⟨hs,ht,?_,hz⟩
    rw [← hu]
    exact (D.rankTwo_realizable_iff_dimension hr (hu.symm ▸ hx)).mp h
  · rintro ⟨hs,ht,hd,hz⟩
    have hn : ∃ n : ℕ, d ^ 2 = 1 + n * d := by
      rcases hd with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    obtain ⟨D,hu,hS,hT⟩ := (rankTwo_abstract_iff e).mpr ⟨hs,ht,hn,hz⟩
    refine ⟨D,hu,hS,hT,(D.rankTwo_realizable_iff_dimension hr (hu.symm ▸ hx)).mpr ?_⟩
    rwa [hu,hS]

end ModularDatum
end CatLib
