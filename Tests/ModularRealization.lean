/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:47:09 +08:00
-/
import CatLib.Classification.Modular.MatrixRealization
import CatLib.Classification.RankThree.Modular.IsingObstruction

/-! Both accept and reject a pair with the same first matrix. Also
exercise a negative dimension, a product, and obstructions that survive
all the abstract modular-datum axioms. -/

open CatLib CatLib.ModularDatum
noncomputable section

namespace ModularRealizationTest

example : JointRealizable (k := ℂ) (0 : Fin 1) !![1] ![1] := by
  exact (jointRealizable_rankOne_iff (by decide)).mpr ⟨rfl,rfl⟩

private def signed : Matrix (Fin 2) (Fin 2) ℂ := !![1,-1;-1,-1]

private theorem signed_realizable : JointRealizable (0 : Fin 2) signed ![1,Complex.I] := by
  apply (jointRealizable_rankTwo_iff (Equiv.refl _)).mpr
  refine ⟨fun _ _ => rfl,rfl,.inl ?_,?_⟩
  · change (-1 : ℂ)^2 = 1
    norm_num
  · change Complex.I^2 + ((-1 : ℂ)^2 - 1)*Complex.I + 1 = 0
    norm_num [Complex.I_sq]

example : PointedRows (0 : Fin 2) signed ![1,Complex.I] := by
  refine jointRealizable_pointed_iff_rows.mp ⟨signed_realizable,?_⟩
  intro i
  fin_cases i <;> norm_num [signed]

example : ¬ JointRealizable (0 : Fin 2) signed ![1,1] := by
  intro h
  have ht := ((jointRealizable_rankTwo_iff (Equiv.refl _)).mp h).2.2.2
  change (1 : ℂ)^2 + ((-1 : ℂ)^2 - 1)*1 + 1 = 0 at ht
  norm_num at ht

example : StandardEntries ((0,0) : Fin 2 × Fin 2)
    (Matrix.of fun i j => signed i.1 j.1 * signed i.2 j.2)
    (fun i => ![1,Complex.I] i.1 * ![1,Complex.I] i.2) :=
  (jointRealizable_iff_of_card_le_five (by decide)).mp (signed_realizable.prod signed_realizable)

example (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : ModularDatum ℂ (Fin 2), D.vacuum = 0 ∧
      (∀ i j k, D.based.coeff i j k = (RankTwo.table n i j k : ℤ)) ∧ ¬ D.IsRealizable :=
  RankTwo.nonrealizable_of_multiplicity n hn

example : ¬ JointRealizable (Ising.spinDatum 1).vacuum Ising.S
    (fun i => ((Ising.spinDatum 1).T i : ℂ)) := by
  obtain ⟨hs,_,h⟩ := Ising.nonrealizable_involutive_diagonal
  rw [← hs,← realizable_iff_joint]
  exact h

example {I : Type*} [Fintype I] [DecidableEq I] (D : ModularDatum ℂ I)
    (h : Fintype.card I ≤ 5) :
    D.IsRealizable ↔ StandardEntries D.vacuum D.S (fun i => (D.T i : ℂ)) :=
  D.realizable_iff_of_card_le_five h

end ModularRealizationTest

#print axioms jointRealizable_iff_of_card_le_five
#print axioms realizable_iff_of_card_le_five
#print axioms jointRealizable_pointed_iff_rows
#print axioms jointRealizable_even_iff
#print axioms JointRealizable.indicator_tests
#print axioms RankTwo.nonrealizable_of_multiplicity
#print axioms Ising.nonrealizable_involutive_diagonal
