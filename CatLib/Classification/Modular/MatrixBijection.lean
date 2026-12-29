/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:12:47 +08:00
-/
module

public import CatLib.Modular.MatrixClasses
public import CatLib.Classification.Modular.StandardClasses
public import CatLib.Classification.Modular.DataLift

/-! # Bijection between ribbon classes and realizable matrix classes -/

@[expose] public section
noncomputable section
namespace CatLib.ModularRankModel
open CategoryTheory
universe u
variable {n : ℕ}

theorem matrixClass_injective (h : n ≤ 5) :
    Function.Injective (matrixClass (n := n)) := by
  intro x y
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
  rw [matrixClass_eq]
  rintro ⟨e⟩
  have hc : Nat.card (SimpleClass X.carrier) ≤ 5 := by
    rw [Nat.card_congr X.numbering.symm,Nat.card_fin]
    exact h
  exact Quotient.sound (e.lifts_of_rank_le_five X.modular.modular hc).equivalent

/-- Distinct ribbon classes produce distinct matrix classes, including
for representatives in any object universe. -/
def matrixClassesEquiv (h : n ≤ 5) :
    Classes.{u} n ≃ RealizedMatrices.Classes n :=
  (classesResize.{u,1} n).trans (Equiv.ofBijective matrixClass
    ⟨matrixClass_injective h,matrixClass_surjective⟩)

theorem card_matrixClasses (h : n ≤ 5) :
    Nat.card (RealizedMatrices.Classes n) = Nat.card (Classes.{u} n) :=
  Nat.card_congr (matrixClassesEquiv.{u} h).symm

end CatLib.ModularRankModel
