/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:15:14 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE6Form
public import CatLib.Models.WZW.Fields.Stabilizer

/-! # The exact Verlinde field at E₆ level three

The words below are lists of simple reflections in zero-based Dynkin order.
Each is checked on the torus by integer arithmetic in the kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open CategoryTheory DynkinType IntermediateField Finset
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₆.shiftedLevel k
local notation "X" => vector hk true
local notation "Q" => zeta (E₆.shiftedLevel k)

private theorem labels (b : Weight E₆ 3) :
    b = ⟨![0,0,0,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![0,0,0,0,0,1],by decide +kernel⟩ ∨
    b = ⟨![0,0,0,0,0,2],by decide +kernel⟩ ∨
    b = ⟨![0,0,0,0,0,3],by decide +kernel⟩ ∨
    b = ⟨![0,0,0,0,1,0],by decide +kernel⟩ ∨
    b = ⟨![0,0,0,0,1,1],by decide +kernel⟩ ∨
    b = ⟨![0,0,0,1,0,0],by decide +kernel⟩ ∨
    b = ⟨![0,0,1,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![0,0,1,0,0,1],by decide +kernel⟩ ∨
    b = ⟨![0,1,0,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![0,1,0,0,0,1],by decide +kernel⟩ ∨
    b = ⟨![1,0,0,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![1,0,0,0,0,1],by decide +kernel⟩ ∨
    b = ⟨![1,0,0,0,0,2],by decide +kernel⟩ ∨
    b = ⟨![1,0,0,0,1,0],by decide +kernel⟩ ∨
    b = ⟨![1,0,1,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![1,1,0,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![2,0,0,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![2,0,0,0,0,1],by decide +kernel⟩ ∨
    b = ⟨![3,0,0,0,0,0],by decide +kernel⟩ := by
  obtain ⟨u,hu⟩ := b
  obtain ⟨x0,x1,x2,x3,x4,x5,rfl⟩ : ∃ x0 x1 x2 x3 x4 x5 : ℕ, u = ![x0,x1,x2,x3,x4,x5] := by
    refine ⟨u 0,u 1,u 2,u 3,u 4,u 5,?_⟩
    funext i
    change Fin 6 at i
    fin_cases i <;> rfl
  rw [level_eq] at hu
  change x0 + 2*x1 + 2*x2 + 3*x3 + 2*x4 + x5 ≤ 3 at hu
  have exhaustive : ∀ (x0 : Fin 4) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 4),
      x0.val + 2*x1.val + 2*x2.val + 3*x3.val + 2*x4.val + x5.val ≤ 3 →
       (x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 0) ∨
      (x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 1) ∨
      (x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 2) ∨
      (x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 3) ∨
      (x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 1 ∧ x5.val = 0) ∨
      (x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 1 ∧ x5.val = 1) ∨
      (x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 1 ∧ x4.val = 0 ∧ x5.val = 0) ∨
      (x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 1 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 0) ∨
      (x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 1 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 1) ∨
      (x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 0) ∨
      (x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 1) ∨
      (x0.val = 1 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 0) ∨
      (x0.val = 1 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 1) ∨
      (x0.val = 1 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 2) ∨
      (x0.val = 1 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 1 ∧ x5.val = 0) ∨
      (x0.val = 1 ∧ x1.val = 0 ∧ x2.val = 1 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 0) ∨
      (x0.val = 1 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 0) ∨
      (x0.val = 2 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 0) ∨
      (x0.val = 2 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 1) ∨
      (x0.val = 3 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 0) := by decide +kernel
  have cases := exhaustive ⟨x0,by omega⟩ ⟨x1,by omega⟩ ⟨x2,by omega⟩ ⟨x3,by omega⟩ ⟨x4,by omega⟩ ⟨x5,by omega⟩ hu
  dsimp only at cases
  rcases cases with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp only [or_true,true_or]

private theorem fixes (b : Weight E₆ 3) : form.Matches 19 b b := by
  rcases labels b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[3,1,2,0,3,4,3,1,2,0,3,5,4,3,1,2,3],by decide +kernel⟩
  · exact ⟨[2,0,3,1,2,4,3,5,4,3,1,2,0,3,2,4,5],by decide +kernel⟩
  · exact ⟨[3,1,2,0,3,4,3,1,2,0,3,5,4,3,1,2,0,3,2,4,3,1,5,4,3],by decide +kernel⟩
  · exact ⟨[0,1,2,3,1,2,0,4,3,1,2,5,4,3,1,2,0],by decide +kernel⟩
  · exact ⟨[0,2,3,4,3,1,2,3,5,4,3,2,0],by decide +kernel⟩
  · exact ⟨[2,0,3,1,2,4,3,1,2,0,3,2,4,3,5,4,3,1,2,0,3,2,4],by decide +kernel⟩
  · exact ⟨[3,1,2,4,3],by decide +kernel⟩
  · exact ⟨[2,0,3,5,4,3,1,2,0,3,2,4,5],by decide +kernel⟩
  · exact ⟨[3,1,2,4,3,2,0,5,4,3,1,2,0,3,2,4,3,1,5,4,3],by decide +kernel⟩
  · exact ⟨[3,1,2,0,4,3,1,2,5,4,3],by decide +kernel⟩
  · exact ⟨[1,3,4,3,1,2,0,3,2,4,5,4,3,1,2,3,4],by decide +kernel⟩
  · exact ⟨[0,2,4,3,1,2,0,3,4,5,4,3,1,2,0,3,4],by decide +kernel⟩
  · exact ⟨[0,1,2,3,2,0,4,3,1,5,4,3,1,2,0,3,2,4,3,1,5],by decide +kernel⟩
  · exact ⟨[2,0,3,1,4,5,4,3,2],by decide +kernel⟩
  · exact ⟨[0,2,3,1,2,0,3,2,4,3,1,2,0,3,5,4,3,1,2,0,3],by decide +kernel⟩
  · exact ⟨[2,3,4,3,1,2,0,3,2,4,3,5,4,3,1,2,0,3,2,4,3,5,4],by decide +kernel⟩
  · exact ⟨[1,2,0,3,1,2,0,4,3,1,2,0,5,4,3,1,2],by decide +kernel⟩
  · exact ⟨[0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,5,4,3,1,2,0,3,2,4,3],by decide +kernel⟩
  · exact ⟨[0,4,3,1,2,0,3,5,4],by decide +kernel⟩
  · exact ⟨[1,3,2,0,4,5,4,3,1,2,0,3,2,4,3,1,5],by decide +kernel⟩

private theorem moves (j : Fin 45) (cop : j.val.Coprime 45) :
    j.val = 1 ∨ j.val = 19 ∨ ∃ b c : Weight E₆ 3, form.Matches j.val b c ∧ b ≠ c := by
  have test : ∀ i : Fin 45, i.val.Coprime 45 →
      i.val = 1 ∨ i.val = 19 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 26 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 34 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 41 ∨ i.val = 43 ∨ i.val = 44 := by decide +kernel
  rcases test j cop with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  all_goals right; right; rw [h]
  · exact ⟨⟨![1,1,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[2,3,1,2,0,4,3,2,5,4,3,1],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,1,0],by decide +kernel⟩,⟨![0,0,1,0,0,1],by decide +kernel⟩,
      ⟨[2,0,3,5,4,3,1,2,3],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,1,0],by decide +kernel⟩,⟨![0,0,0,0,0,2],by decide +kernel⟩,
      ⟨[0,1,2,0,3,1,2,0,3,2,5,4,3,1,2],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,1,0,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,0,2],by decide +kernel⟩,
      ⟨[5,4,3,1,2,0,3],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,1,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,1,1],by decide +kernel⟩,
      ⟨[0,1,3,1,2,4,5,4,3,1,2,0,3],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,1,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[0,2,3,1,2,0,3,4,3,1,5,4,3,1],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![2,0,0,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[1,2,3,1,2,3,4,3,1,2,3,4,5,4,3,1,2,3,4,5],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![2,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,2],by decide +kernel⟩,⟨![0,1,0,0,0,1],by decide +kernel⟩,
      ⟨[0,3,1,2,3,4,5],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,1,1],by decide +kernel⟩,⟨![0,0,0,0,0,3],by decide +kernel⟩,
      ⟨[1,2,3,1,2,3,4,3,1,2,3,4,5,4,3],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![3,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,1,1],by decide +kernel⟩,
      ⟨[1,3,2,0,4,3,1,2,3,5,4,3],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![2,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,2],by decide +kernel⟩,
      ⟨[0,1,2,0,3,4,3,1,2,5,4],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,1,0,0,1],by decide +kernel⟩,
      ⟨[2,3,1,2,0,3,4,3,1,5,4,3,1],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,2],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[0,1,2,0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,3,1],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,0,0,0,2],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[0,2,3,1,4,3,2,0,5,4,3,1,2,3,4,5],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,0,0,0,0],by decide +kernel⟩,⟨![0,1,0,0,0,1],by decide +kernel⟩,
      ⟨[2,4,3,1,5,4,3,2,0],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,1,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,1,0],by decide +kernel⟩,
      ⟨[3,1,2,0,3,4,3,2,5],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,0,0,1,0],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[0,1,2,0,3,1,2,0,3,2,5,4,3],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,1,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[5,4,3,1,2,0,3,2,4],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,1,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,1,1],by decide +kernel⟩,
      ⟨[0,1,3,1,2,4,5,4,3,1,2,0,3],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,3],by decide +kernel⟩,⟨![0,0,0,0,1,1],by decide +kernel⟩,
      ⟨[3,1,2,4,3,1,2,3,5,4,3,1,2,3,4],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[0,1,2,0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,3,1,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0],by decide +kernel⟩,by decide +kernel⟩

theorem level_three_verlinde :
    eigenvalueField E₆ 3 = powerField 45 19 := by
  apply powerField_eq (by decide) (show eigenvalueField E₆ 3 ≤ cyclotomic 45 from upper)
  · intro σ g
    exact form.fixed σ (e := 19) g fixes
  intro σ fix j cop g
  rcases moves j cop with h|h|⟨b,c,h,ne⟩
  · exact Or.inl h
  · exact Or.inr h
  exact False.elim (form.moved (k := 3) σ (e := j.val) g h ne fix)

theorem level_three_gap : eigenvalueField E₆ 3 ≠ cyclotomic 45 := by
  rw [level_three_verlinde]
  exact powerField_ne (by decide) (by decide) (by decide)

end CatLib.WZW.TypeE6
