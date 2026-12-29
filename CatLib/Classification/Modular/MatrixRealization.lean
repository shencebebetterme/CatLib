/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:39:51 +08:00
-/
module

public import CatLib.Classification.RankThree.Modular.Realization
public import CatLib.Classification.RankFour.Modular.Realization
public import CatLib.Classification.RankFive.Modular.Realization

/-! # Realizability of pairs of modular matrices in small rank

A single finite set of labels indexes an unnormalized S-matrix and the
diagonal T of inverse twists. A certificate only checks the proposed
entries using a finite choice of numberings and row lookups. Every
certificate constructs a modular category. Conversely, at rank at most
five every categorical realization admits one of these certificates.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum

variable {I : Type*} [Fintype I] {u : I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- Realization on a singleton is exactly normalization at the vacuum. -/
theorem jointRealizable_rankOne_iff (hc : Fintype.card I = 1) :
    JointRealizable u S T ↔ S u u = 1 ∧ T u = 1 := by
  classical
  constructor
  · intro h
    obtain ⟨D,rfl,rfl,ht,_⟩ := (jointRealizable_iff u S T).mp h
    exact ⟨D.dim_vacuum, by rw [← ht,D.T_vacuum,Units.val_one]⟩
  · rintro ⟨hs,ht⟩
    let := Fintype.card_le_one_iff_subsingleton.mp hc.le
    let e : Unit ≃ I := Fintype.equivOfCardEq (by simp [hc])
    let Q : PreMetricForm ℂ Unit := ⟨fun _ => 1,fun _ => rfl,by simp [polarization]⟩
    apply (JointRealizable.reindex_iff e).mp
    refine jointRealizable_of_metric Q 1 (Subsingleton.elim _ _)
      (fun _ _ => Subsingleton.elim _ _) (fun _ => one_pow _) ?_ ?_
    · intro i j
      rw [Matrix.submatrix_apply,Subsingleton.elim (e i) u,hs]
      simp [Q, PreMetricForm.pointedS, polarization]
    · intro i
      rw [Function.comp_apply,Subsingleton.elim (e i) u,ht]
      simp [Q]

/-- A numerical certificate. The families are allowed to overlap.
In particular a pointed product may be certified in either way. -/
inductive StandardEntries (u : I) (S : Matrix I I ℂ) (T : I → ℂ) : Prop
  | pointed (p : PointedRows u S T)
  | rankTwo (e : Fin 2 ≃ I) (unit : e 0 = u) (p : RankTwoEntries e S T)
  | ising (e : Fin 3 ≃ I) (unit : e 0 = u) (p : IsingEntries e S T)
  | even (k : ℕ) (odd : k % 2 = 1) (pos : 3 ≤ k) (e : Fin (k/2+1) ≃ I) (unit : e 0 = u)
      (p : EvenEntries k e S T (T (e ⟨1,by omega⟩) ^ ((k+3)/2)))
  | product (p : RankTwoProductEntries u S T)
  | levelFour (e : Fin 5 ≃ I) (unit : e 0 = u) (p : LevelFourEntries e S T)
  | adjointThree (e : Fin 5 ≃ I) (unit : e 0 = u) (p : AdjointThreeEntries e S T)

/-- Sufficiency holds in every rank, in particular for all signed
metric forms and for all the even parts at odd level. -/
theorem StandardEntries.realizes (h : StandardEntries u S T) : JointRealizable u S T := by
  classical
  cases h with
  | pointed p => exact (jointRealizable_pointed_iff_rows.mpr p).1
  | rankTwo e hu p => exact hu ▸ (jointRealizable_rankTwo_iff e).mpr p
  | ising e hu p => exact hu ▸ p.realizes
  | even _ odd _ e hu p => exact hu ▸ (p.realizes odd).1
  | product p => exact p.realizes
  | levelFour e hu p => exact hu ▸ p.realizes.1
  | adjointThree e hu p => exact hu ▸ p.realizes.1

/-- Complete test for arbitrary complex matrices with at most five
labels, including nonpositive ribbon dimensions. -/
theorem jointRealizable_iff_of_card_le_five (hc : Fintype.card I ≤ 5) :
    JointRealizable u S T ↔ StandardEntries u S T := by
  refine ⟨fun h => ?_, StandardEntries.realizes⟩
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨u⟩
  have cases : Fintype.card I = 1 ∨ Fintype.card I = 2 ∨ Fintype.card I = 3 ∨
      Fintype.card I = 4 ∨ Fintype.card I = 5 := by omega
  rcases cases with a | a | a | a | a
  · let := Fintype.card_le_one_iff_subsingleton.mp a.le
    apply StandardEntries.pointed
    refine jointRealizable_pointed_iff_rows.mp ⟨h,fun i => ?_⟩
    rw [Subsingleton.elim i u,((jointRealizable_rankOne_iff a).mp h).1,one_pow]
  · obtain ⟨e,he⟩ := vacuum_numbering u (Nat.card_eq_fintype_card.trans a)
    exact .rankTwo e he ((jointRealizable_rankTwo_iff e).mp (he.symm ▸ h))
  · rcases (jointRealizable_rankThree_iff a).mp h with p | ⟨e,hu,p⟩ | ⟨e,hu,p⟩
    · exact .pointed p
    · exact .ising e hu p
    · exact .even 5 (by decide) (by decide) e hu p
  · rcases (jointRealizable_rankFour_iff a).mp h with p | ⟨e,hu,p⟩ | p
    · exact .pointed p
    · exact .even 7 (by decide) (by decide) e hu p
    · exact .product p
  · rcases (jointRealizable_rankFive_iff a).mp h with p | ⟨e,hu,p|p|p⟩
    · exact .pointed p
    · exact .levelFour e hu p
    · exact .even 9 (by decide) (by decide) e hu p
    · exact .adjointThree e hu p

/-- The same test detects a categorification respecting the integral
row lattice of an abstract modular datum. -/
theorem realizable_iff_of_card_le_five [DecidableEq I] (D : ModularDatum ℂ I)
    (hc : Fintype.card I ≤ 5) :
    D.IsRealizable ↔ StandardEntries D.vacuum D.S (fun i => (D.T i : ℂ)) :=
  D.realizable_iff_joint.trans (jointRealizable_iff_of_card_le_five hc)

end CatLib.ModularDatum
