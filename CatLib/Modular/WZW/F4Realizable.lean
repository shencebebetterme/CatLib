/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:33:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortGraphPair
public import CatLib.Modular.WZW.F4Short

/-! # Simple highest modules for all F₄ alcove labels

Six tensors of short roots add to the highest long root. Their
contraction gives the remaining end node, and its exterior tensor
gives the adjacent long node. Thus every fundamental label occurs.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup QuantumGroup.Lusztig QuantumGroup.F4Vector
set_option backward.isDefEq.respectTransparency false

namespace F4Short

/-- The six terms, paired along the five arrows of colors 3, 2, 1, 2, 3. -/
def matching : graph.Matching (Pi.single 0 1) (Fin 6) where
  x := ![0,1,2,3,5,7]
  y := ![7,5,3,2,1,0]
  r := ![![0,1,2,3,4,5], ![0,1,3,2,4,5], ![0,2,1,4,3,5], ![1,0,2,3,5,4]]
  z := ![![0,1,2,2], ![0,1,2,1], ![0,1,1,1], ![0,0,1,1], ![0,0,0,1], ![0,0,0,0]]
  left := {
    bound := by decide
    noSecond := by intro s; cases s <;> decide
    inactive := by intro s; cases s <;> decide
    active := by intro s; cases s <;> decide }
  right := {
    bound := by decide
    noSecond := by intro s; cases s <;> decide
    inactive := by intro s; cases s <;> decide
    active := by intro s; cases s <;> decide }
  total := by decide
  distinct := by decide
  invol := by decide
  reflect := by decide
  shift := by decide

variable (k : ℕ)
local notation "D" => DynkinType.F₄.quantumDatum k
local notation "X" => WeightModule.tensor (module26 k) (module26 k)

theorem adjoint_highest :
    GradedHighest (Pi.single 0 1) (X) (matching.contraction D valid) :=
  matching.highest D valid 5 (by decide)

theorem realizable_zero : Realizable D (Pi.single 0 1) := ⟨_, _, adjoint_highest k⟩

private theorem bound_four : ∀ b j, -4 ≤ (X).p.degree b j ∧ (X).p.degree b j ≤ 4 := by
  rintro ⟨b,c⟩ j
  change -4 ≤ (module26 k).p.degree b j + (module26 k).p.degree c j ∧
    (module26 k).p.degree b j + (module26 k).p.degree c j ≤ 4
  have := bound k b j
  have := bound k c j
  omega

private theorem two_ne (i : Fin 4) : quantumInteger ℂ ((D).param i) 2 ≠ 0 := by
  intro h
  have hd := (DynkinType.F₄.quantumInteger_eq_zero_iff k i 2).mp h
  have he := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hp := DynkinType.F₄.corootScale_pos i
  unfold DynkinType.corootScale at hp
  rw [DynkinType.dualCoxeter_F₄] at he
  have := Nat.le_mul_of_pos_left (k+9) hp
  omega

theorem realizable_one : Realizable D (Pi.single 1 1) := by
  refine ⟨_, _, (adjoint_highest k).endNode_four (bound_four k) (two_ne k) _ ?_⟩
  funext j
  change fundamentalDegree (0 : Fin 4) j +
    (fundamentalDegree (0 : Fin 4) j + (1 : ℤ) * -CartanMatrix.F₄ 0 j) =
      ((Pi.single (1 : Fin 4) 1 : Fin 4 → ℕ) j : ℤ)
  revert j
  decide

end F4Short

theorem DynkinType.realizable_fundamental_F₄ (k : ℕ) (i : Fin 4) :
    Realizable (F₄.quantumDatum k) (Pi.single i 1) := by
  fin_cases i
  · exact F4Short.realizable_zero k
  · exact F4Short.realizable_one k
  · exact F4Short.realizable_two k
  · exact F4Short.realizable_three k

namespace Weight
variable {k : ℕ} (a : Weight .F₄ k)

theorem realizable_F₄ : Realizable (DynkinType.F₄.quantumDatum k) a.val :=
  a.realizable_of_fundamental fun i _ => DynkinType.realizable_fundamental_F₄ k i

theorem highestVector_ne_zero_F₄ : a.highestVector ≠ 0 :=
  a.realizable_F₄.highestVector_ne_zero

theorem exists_simple_F₄ :
    ∃ X : DynkinType.F₄.WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.realizable_F₄.simple

end Weight
end CatLib.WZW
