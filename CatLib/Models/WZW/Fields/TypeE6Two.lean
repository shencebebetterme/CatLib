/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:13:56 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE6Form
public import CatLib.Models.WZW.Fields.Stabilizer

/-! # The exact Verlinde field at E₆ level two

The words below are lists of simple reflections in zero-based Dynkin order.
Each is checked on the torus by integer arithmetic in the kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₆.shiftedLevel k
local notation "X" => vector hk true
local notation "Q" => zeta (E₆.shiftedLevel k)

private theorem labels (b : Weight E₆ 2) :
    b = ⟨![0,0,0,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![0,0,0,0,0,1],by decide +kernel⟩ ∨
    b = ⟨![0,0,0,0,0,2],by decide +kernel⟩ ∨
    b = ⟨![0,0,0,0,1,0],by decide +kernel⟩ ∨
    b = ⟨![0,0,1,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![0,1,0,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![1,0,0,0,0,0],by decide +kernel⟩ ∨
    b = ⟨![1,0,0,0,0,1],by decide +kernel⟩ ∨
    b = ⟨![2,0,0,0,0,0],by decide +kernel⟩ := by
  obtain ⟨u,hu⟩ := b
  obtain ⟨x0,x1,x2,x3,x4,x5,rfl⟩ : ∃ x0 x1 x2 x3 x4 x5 : ℕ, u = ![x0,x1,x2,x3,x4,x5] := by
    refine ⟨u 0,u 1,u 2,u 3,u 4,u 5,?_⟩
    funext i
    change Fin 6 at i
    fin_cases i <;> rfl
  rw [level_eq] at hu
  change x0 + 2*x1 + 2*x2 + 3*x3 + 2*x4 + x5 ≤ 2 at hu
  have cases : (x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) ∨
      (x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 1) ∨
      (x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 2) ∨
      (x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 1 ∧ x5 = 0) ∨
      (x0 = 0 ∧ x1 = 0 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) ∨
      (x0 = 0 ∧ x1 = 1 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) ∨
      (x0 = 1 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) ∨
      (x0 = 1 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 1) ∨
      (x0 = 2 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) := by omega
  rcases cases with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp only [or_true,true_or]

private theorem fixes (b : Weight E₆ 2) : form.Matches 13 b b := by
  rcases labels b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0,1,2,0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,3,1,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0],by decide +kernel⟩
  · exact ⟨[0,1,2,0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,3,1],by decide +kernel⟩
  · exact ⟨[1,2,3,1,2,3,4,3,1,2,3,4,5,4,3,1,2,3,4,5],by decide +kernel⟩
  · exact ⟨[1,2,3,1,2,3,4,3,1,2,3,4,5,4,3,1,2,3,4,5],by decide +kernel⟩
  · exact ⟨[0,1,2,0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,3,1],by decide +kernel⟩
  · exact ⟨[0,1,2,0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,3,1,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0],by decide +kernel⟩
  · exact ⟨[1,2,3,1,2,3,4,3,1,2,3,4,5,4,3,1,2,3,4,5],by decide +kernel⟩
  · exact ⟨[0,1,2,0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,3,1,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0],by decide +kernel⟩
  · exact ⟨[0,1,2,0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,3,1],by decide +kernel⟩

private theorem moves (j : Fin 42) (cop : j.val.Coprime 42) :
    j.val = 1 ∨ j.val = 13 ∨ ∃ b c : Weight E₆ 2, form.Matches j.val b c ∧ b ≠ c := by
  have test : ∀ i : Fin 42, i.val.Coprime 42 →
      i.val = 1 ∨ i.val = 13 ∨ i.val = 5 ∨ i.val = 11 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨ i.val = 25 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 := by decide +kernel
  rcases test j cop with h|h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  all_goals right; right; rw [h]
  · exact ⟨⟨![0,0,0,0,1,0],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[4,3,1,2,0,3,5,4,3,2],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0],by decide +kernel⟩,⟨![1,0,0,0,0,1],by decide +kernel⟩,
      ⟨[1,2,0,3,4,3,1,2,0,5,4],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,1,0],by decide +kernel⟩,
      ⟨[2,0,3,4,3,1,2,3,5,4],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,2],by decide +kernel⟩,⟨![0,0,0,0,1,0],by decide +kernel⟩,
      ⟨[4,3,1,2,5,4,3],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,0,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,0,0],by decide +kernel⟩,
      ⟨[0,1,2,0,4,3,5,4,3,1,2],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0],by decide +kernel⟩,⟨![1,0,0,0,0,1],by decide +kernel⟩,
      ⟨[1,2,0,3,4,3,1,2,0,5,4],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,1,0],by decide +kernel⟩,⟨![0,0,0,0,0,2],by decide +kernel⟩,
      ⟨[3,1,2,4,3,5,4],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,0,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,0,0],by decide +kernel⟩,
      ⟨[0,1,2,0,4,3,5,4,3,1,2],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![1,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,1],by decide +kernel⟩,
      ⟨[0,1,2,0,3,1,2,0,3,2,4,3,1,2,0,3,2,4,3,1,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0],by decide +kernel⟩,by decide +kernel⟩

theorem level_two_verlinde :
    eigenvalueField E₆ 2 = powerField 42 13 := by
  apply powerField_eq (by decide) (show eigenvalueField E₆ 2 ≤ cyclotomic 42 from upper)
  · intro σ g
    exact form.fixed σ (e := 13) g fixes
  intro σ fix j cop g
  rcases moves j cop with h|h|⟨b,c,h,ne⟩
  · exact Or.inl h
  · exact Or.inr h
  exact False.elim (form.moved (k := 2) σ (e := j.val) g h ne fix)

theorem level_two_gap : eigenvalueField E₆ 2 ≠ cyclotomic 42 := by
  rw [level_two_verlinde]
  exact powerField_ne (by decide) (by decide) (by decide)

end CatLib.WZW.TypeE6
