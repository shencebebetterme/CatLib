/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:09:49 +08:00
-/
module

public import CatLib.Modular.WZW.TypeASummand

@[expose] public section

/-! # The vector fusion graph of the level-four A₂ alcove -/

namespace CatLib.WZW.SpecialLinearThree

abbrev typeA := DynkinType.A 2 (by decide)
abbrev Label := Weight typeA 4

/-- The first five weights have trivial central character. We order them
as in the rank-five fusion table. -/
def weight : Fin 15 → Label :=
  ![⟨![0,0], by decide⟩, ⟨![1,1], by decide⟩, ⟨![2,2], by decide⟩,
    ⟨![3,0], by decide⟩, ⟨![0,3], by decide⟩, ⟨![1,0], by decide⟩,
    ⟨![0,1], by decide⟩, ⟨![2,0], by decide⟩, ⟨![0,2], by decide⟩,
    ⟨![1,2], by decide⟩, ⟨![2,1], by decide⟩, ⟨![4,0], by decide⟩,
    ⟨![0,4], by decide⟩, ⟨![1,3], by decide⟩, ⟨![3,1], by decide⟩]

noncomputable def weights : Fin 15 ≃ Label := Equiv.ofBijective weight (by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun i j => (show ∀ i j, weight i = weight j → i = j by decide +kernel) i j,
    by decide +kernel⟩)

theorem integral_iff : ∀ i, (weight i).val 0 % 3 = (weight i).val 1 % 3 ↔ i.val < 5 := by
  decide +kernel

/-- Successors and predecessors are kept as short sums, so multiplication
on the integral sector can be computed by repeated steps in the whole alcove. -/
def successors : Fin 15 → Finset (Fin 15) :=
  ![{5}, {5,8,10}, {10,13}, {10,11}, {8,13},
    {6,7}, {0,1}, {1,3}, {6,9}, {1,2,4},
    {7,9,14}, {14}, {4}, {9,12}, {2,3}]

def predecessors : Fin 15 → Finset (Fin 15) :=
  ![{6}, {6,7,9}, {9,14}, {7,14}, {9,12},
    {0,1}, {5,8}, {5,10}, {1,4}, {8,10,13},
    {1,2,3}, {3}, {13}, {2,4}, {10,11}]

theorem reverse : ∀ i j, i ∈ predecessors j ↔ j ∈ successors i := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem step_iff : ∀ i j, (∃ s : Fin 3, (weight j).degree =
    (weight i).degree + TypeA.eps s) ↔ j ∈ successors i := by decide +kernel

theorem vector : weight 5 = TypeA.exterior (n := 2) (k := 4) (by decide) (by decide) 1 := by
  decide +kernel

end CatLib.WZW.SpecialLinearThree
