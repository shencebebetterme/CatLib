/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:24:02 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE8Graph

/-! # E₈ at level 3 by return counts on the adjoint graph -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

namespace Level3
local notation "X" => Weight E₈ 3
local notation "V" => adjoint (k := 3) (by decide)
local notation "O" => Weight.vacuum E₈ 3
local notation "I" => Fin 5

def label : I → X :=
  ![⟨![0,0,0,0,0,0,0,0],by decide⟩,
    ⟨![0,0,0,0,0,0,0,1],by decide⟩,
    ⟨![0,0,0,0,0,0,1,0],by decide⟩,
    ⟨![0,1,0,0,0,0,0,0],by decide⟩,
    ⟨![1,0,0,0,0,0,0,0],by decide⟩]

def labels : (I) ≃ (X) := Equiv.ofBijective label (by
  constructor
  · intro i j; exact (show ∀ i j, label i = label j → i = j by decide +kernel) i j
  intro a
  have le := a.property
  rw [level_eq] at le
  have aux : ∀ (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 1) (x3 : Fin 1) (x4 : Fin 1) (x5 : Fin 1) (x6 : Fin 2) (x7 : Fin 2),
      2*x0.val+3*x1.val+4*x2.val+6*x3.val+5*x4.val+4*x5.val+3*x6.val+2*x7.val ≤ 3 →
      ∃ j, ![x0.val,x1.val,x2.val,x3.val,x4.val,x5.val,x6.val,x7.val] = (label j).val := by decide +kernel
  obtain ⟨j,h⟩ := aux ⟨a.val 0,by omega⟩ ⟨a.val 1,by omega⟩ ⟨a.val 2,by omega⟩ ⟨a.val 3,by omega⟩ ⟨a.val 4,by omega⟩ ⟨a.val 5,by omega⟩ ⟨a.val 6,by omega⟩ ⟨a.val 7,by omega⟩ le
  refine ⟨j,Subtype.ext (h.symm.trans ?_)⟩
  funext i
  change Fin 8 at i
  fin_cases i <;> rfl)

def G : Matrix (I) (I) ℕ := Matrix.of ![
    ![0,1,0,0,0],
    ![1,1,1,0,1],
    ![0,1,0,1,1],
    ![0,0,1,0,1],
    ![0,1,1,1,1]]

theorem entries : ∀ i j, mult (V) (labels i) (labels j) = G i j := by
  have test : ∀ i j : I, (if ∃ p, (label j).degree = (label i).degree + step p then (1:ℤ) else 0) +
      (if label j = label i then ((univ.filter fun x => (label i).val x ≠ 0).card : ℤ) -
        (if E₈.level (label i).val = 3 then 1 else 0) else 0) = G i j := by decide +kernel
  exact fun i j => graph _ _ _ _ (test i j)

def square : Matrix (I) (I) ℕ := Matrix.of ![
    ![1,1,1,0,1],
    ![1,4,2,2,3],
    ![1,2,3,1,3],
    ![0,2,1,2,2],
    ![1,3,3,2,4]]

theorem square_eq : G ^ 2 = square := by
  rw [sq]
  apply Matrix.ext
  exact (show ∀ i j : I, (G * G) i j = square i j by decide +kernel)

theorem force {S : X → Prop} (s : FusionClosed S) (a : X) (m : S a) (p : a ≠ O) :
    S (V) := by
  by_contra ne
  have h := FusionWalk.force labels (V) entries 0 (by change label 0 = O; decide +kernel) 2 (by rw [square_eq]; decide +kernel)
    (by rw [square_eq]; decide +kernel) (by rw [square_eq]; decide +kernel) s a m p ne
  apply ne
  refine FusionWalk.obstruction labels (V) entries 0 (by change label 0 = O; decide +kernel) 2 s h ?_
  intro r u d e
  have z1 := d 1 (by decide +kernel)
  have z4 := d 4 (by decide +kernel)
  have m2 := e 2
  have p2 : (G ^ 2) 0 = ![1,1,1,0,1] ∧ (G ^ 2) 2 2 = 3 := by
    rw [square_eq]
    constructor
    · apply funext; decide +kernel
    decide +kernel
  rw [p2.1,p2.2] at m2
  have m3 := e 3
  have p3 : (G ^ 3) 0 = ![1,4,2,2,3] ∧ (G ^ 3) 2 2 = 6 := by
    rw [pow_succ G 2,square_eq]
    constructor
    · apply funext; decide +kernel
    decide +kernel
  rw [p3.1,p3.2] at m3
  simp [Fin.sum_univ_succ] at m2 m3
  omega

end Level3
end CatLib.WZW.TypeE8
