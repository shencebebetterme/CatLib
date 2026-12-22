/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:07:11 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE8Orbit

/-! # Exceptional powers fixing the full E₈ character table -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
set_option synthInstance.maxSize 10000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "N" => E₈.shiftedLevel k
local notation "X" => adjoint hk
set_option maxRecDepth 6000

theorem three_matches (a : Weight E₈ 3) : form.Matches 10 a a := by
  have le := a.property
  rw [level_eq] at le
  have aux : ∀ (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 1) (i3 : Fin 1) (i4 : Fin 1) (i5 : Fin 1) (i6 : Fin 2) (i7 : Fin 2),
      2*i0.val+3*i1.val+4*i2.val+6*i3.val+5*i4.val+4*i5.val+3*i6.val+2*i7.val ≤ 3 →
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,0,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,0,0,0,1]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,0,0,1,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,1,0,0,0,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![1,0,0,0,0,0,0,0]) := by decide +kernel
  have q := aux ⟨a.val 0,by omega⟩ ⟨a.val 1,by omega⟩ ⟨a.val 2,by omega⟩ ⟨a.val 3,by omega⟩ ⟨a.val 4,by omega⟩ ⟨a.val 5,by omega⟩ ⟨a.val 6,by omega⟩ ⟨a.val 7,by omega⟩ le
  have cases : (a = ⟨![0,0,0,0,0,0,0,0],by decide⟩) ∨
      (a = ⟨![0,0,0,0,0,0,0,1],by decide⟩) ∨
      (a = ⟨![0,0,0,0,0,0,1,0],by decide⟩) ∨
      (a = ⟨![0,1,0,0,0,0,0,0],by decide⟩) ∨
      (a = ⟨![1,0,0,0,0,0,0,0],by decide⟩) := by
    have iff_val (b : Weight E₈ _) : a = b ↔ a.val = b.val := ⟨fun h => h ▸ rfl,Subtype.ext⟩
    simp only [iff_val]
    have eq : a.val = ![a.val 0,a.val 1,a.val 2,a.val 3,a.val 4,a.val 5,a.val 6,a.val 7] := by
      funext j
      change Fin 8 at j
      fin_cases j <;> rfl
    change (a.val = ![0,0,0,0,0,0,0,0]) ∨
      (a.val = ![0,0,0,0,0,0,0,1]) ∨
      (a.val = ![0,0,0,0,0,0,1,0]) ∨
      (a.val = ![0,1,0,0,0,0,0,0]) ∨
      (a.val = ![1,0,0,0,0,0,0,0])
    rw [eq]
    exact q
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact ⟨[3,1,2,0,3,4,3,1,2,0,5,4,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,7,6,5,
      4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,1,2,3,4,5,7,6,5,4,3,1,2,3],by decide +kernel⟩
  · exact ⟨[3,1,2,0,3,4,3,1,2,0,5,4,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,7,6,5,
      4,3,1,2,0,3,2,4,3,1,5,4,3,6],by decide +kernel⟩
  · exact ⟨[3,1,2,0,3,4,3,1,2,0,5,4,6,5,4,3,1,2,0,3,2,4,3,5,7,6,5,4,3,1,2,3],by decide +kernel⟩
  · exact ⟨[1,2,0,3,1,2,0,3,4,3,1,2,0,5,4,3,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,
      3,7,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,1,2,3,4,5,7,6,5,4,3,1,2,0,
      3,2],by decide +kernel⟩
  exact ⟨[0,1,2,3,2,0,4,3,5,4,3,1,2,0,3,2,4,3,5,4,6,5,4,3,1,2,0,3,2,4,3,1,5,4,6,7,
      6,5,4,3,1,2,0,3,2,4,3,1,5,4,6,5],by decide +kernel⟩

theorem five_matches (a : Weight E₈ 5) : form.Matches 6 a a := by
  have le := a.property
  rw [level_eq] at le
  have aux : ∀ (i0 : Fin 3) (i1 : Fin 2) (i2 : Fin 2) (i3 : Fin 1) (i4 : Fin 2) (i5 : Fin 2) (i6 : Fin 2) (i7 : Fin 3),
      2*i0.val+3*i1.val+4*i2.val+6*i3.val+5*i4.val+4*i5.val+3*i6.val+2*i7.val ≤ 5 →
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,0,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,0,0,0,1]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,0,0,0,2]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,0,0,1,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,0,0,1,1]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,0,1,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,0,0,1,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,0,1,0,0,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,1,0,0,0,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![0,1,0,0,0,0,0,1]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![1,0,0,0,0,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![1,0,0,0,0,0,0,1]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![1,0,0,0,0,0,1,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![1,1,0,0,0,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val,i7.val] = ![2,0,0,0,0,0,0,0]) := by decide +kernel
  have q := aux ⟨a.val 0,by omega⟩ ⟨a.val 1,by omega⟩ ⟨a.val 2,by omega⟩ ⟨a.val 3,by omega⟩ ⟨a.val 4,by omega⟩ ⟨a.val 5,by omega⟩ ⟨a.val 6,by omega⟩ ⟨a.val 7,by omega⟩ le
  have cases : (a = ⟨![0,0,0,0,0,0,0,0],by decide⟩) ∨
      (a = ⟨![0,0,0,0,0,0,0,1],by decide⟩) ∨
      (a = ⟨![0,0,0,0,0,0,0,2],by decide⟩) ∨
      (a = ⟨![0,0,0,0,0,0,1,0],by decide⟩) ∨
      (a = ⟨![0,0,0,0,0,0,1,1],by decide⟩) ∨
      (a = ⟨![0,0,0,0,0,1,0,0],by decide⟩) ∨
      (a = ⟨![0,0,0,0,1,0,0,0],by decide⟩) ∨
      (a = ⟨![0,0,1,0,0,0,0,0],by decide⟩) ∨
      (a = ⟨![0,1,0,0,0,0,0,0],by decide⟩) ∨
      (a = ⟨![0,1,0,0,0,0,0,1],by decide⟩) ∨
      (a = ⟨![1,0,0,0,0,0,0,0],by decide⟩) ∨
      (a = ⟨![1,0,0,0,0,0,0,1],by decide⟩) ∨
      (a = ⟨![1,0,0,0,0,0,1,0],by decide⟩) ∨
      (a = ⟨![1,1,0,0,0,0,0,0],by decide⟩) ∨
      (a = ⟨![2,0,0,0,0,0,0,0],by decide⟩) := by
    have iff_val (b : Weight E₈ _) : a = b ↔ a.val = b.val := ⟨fun h => h ▸ rfl,Subtype.ext⟩
    simp only [iff_val]
    have eq : a.val = ![a.val 0,a.val 1,a.val 2,a.val 3,a.val 4,a.val 5,a.val 6,a.val 7] := by
      funext j
      change Fin 8 at j
      fin_cases j <;> rfl
    change (a.val = ![0,0,0,0,0,0,0,0]) ∨
      (a.val = ![0,0,0,0,0,0,0,1]) ∨
      (a.val = ![0,0,0,0,0,0,0,2]) ∨
      (a.val = ![0,0,0,0,0,0,1,0]) ∨
      (a.val = ![0,0,0,0,0,0,1,1]) ∨
      (a.val = ![0,0,0,0,0,1,0,0]) ∨
      (a.val = ![0,0,0,0,1,0,0,0]) ∨
      (a.val = ![0,0,1,0,0,0,0,0]) ∨
      (a.val = ![0,1,0,0,0,0,0,0]) ∨
      (a.val = ![0,1,0,0,0,0,0,1]) ∨
      (a.val = ![1,0,0,0,0,0,0,0]) ∨
      (a.val = ![1,0,0,0,0,0,0,1]) ∨
      (a.val = ![1,0,0,0,0,0,1,0]) ∨
      (a.val = ![1,1,0,0,0,0,0,0]) ∨
      (a.val = ![2,0,0,0,0,0,0,0])
    rw [eq]
    exact q
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[4,3,1,2,0,3,2,4,5,4,3,1,2,0,3,2,4,3,5,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,6,7,
      6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,1,2,3,7,6,5,4],by decide +kernel⟩
  · exact ⟨[4,3,1,2,0,3,2,4,5,4,3,1,2,0,3,2,4,3,5,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,6,7,
      6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,6,5,4],by decide +kernel⟩
  · exact ⟨[2,0,3,1,2,3,4,3,1,2,0,3,5,4,3,1,2,0,3,6,5,4,3,1,2,3,7,6,5,4,3,1,2,0,3,2,
      4,3,1,5,4,3,2,0,6,5,4,3,1,2,3,4,5,6,7,6,5,4,3,1,2,0,3,2],by decide +kernel⟩
  · exact ⟨[4,3,1,2,0,3,2,4,5,4,3,1,2,0,3,2,4,3,5,6,5,4,3,1,2,0,3,2,4,5,7,6,5,4,3,1,
      2,0,3,2,4,3,5,4],by decide +kernel⟩
  · exact ⟨[1,3,2,0,4,3,1,2,5,4,3,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,7,6,5,4,3,
      1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,1,2,3,4,5,7,6,5,4,3,1],by decide +kernel⟩
  · exact ⟨[4,3,1,2,0,3,2,4,5,4,3,1,2,0,3,4,6,5,4,3,1,2,0,3,4,7,6,5,4,3,1,2,3,4],by decide +kernel⟩
  · exact ⟨[4,3,1,2,0,3,5,4,3,1,2,0,3,6,5,4,3,1,2,3,7,6,5,4],by decide +kernel⟩
  · exact ⟨[2,0,3,1,2,3,4,3,1,2,5,4,3,6,7,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,
      1,2,3,4,5,6,7,6,5,4,3,1,2,0,3,2],by decide +kernel⟩
  · exact ⟨[4,3,1,2,0,3,5,4,3,1,2,0,3,4,5,6,5,4,3,1,2,0,3,2,4,5,7,6,5,4,3,1,2,0,3,2,
      4,3,5,4],by decide +kernel⟩
  · exact ⟨[1,3,2,0,4,3,5,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,7,6,5,4,3,1,2,0,3,
      2,4,3,1,5,4,3,2,0,6,5,4,3,1,2,3,4,5,7,6,5,4,3,1],by decide +kernel⟩
  · exact ⟨[4,3,1,2,0,3,4,5,4,3,1,2,0,3,2,4,6,5,4,3,1,2,0,3,2,4,3,5,6,7,6,5,4,3,1,2,
      0,3,2,4,3,1,5,4,3,6,5,4],by decide +kernel⟩
  · exact ⟨[2,0,3,1,2,3,4,3,1,2,0,5,4,3,1,2,6,5,4,3,7,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,
      2,0,6,5,4,3,1,2,3,4,5,6,7,6,5,4,3,1,2,0,3,2],by decide +kernel⟩
  · exact ⟨[0,2,3,1,4,5,4,3,1,2,0,3,2,4,3,1,5,4,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,6,7,
      6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,1,2,3,4,7,6,5,4,3,2,0],by decide +kernel⟩
  · exact ⟨[3,1,2,0,3,4,3,1,2,0,3,2,4,5,4,3,1,2,0,3,2,4,3,5,6,5,4,3,1,2,0,3,2,4,3,1,
      5,4,3,6,5,7,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,1,2,3,7,6,5,4,3,1,
      2,3],by decide +kernel⟩
  exact ⟨[0,2,3,5,4,3,1,2,0,3,2,4,3,5,4,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,7,6,
      5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,6,5,4,3,1,2,3,4,5,7,6,5,4,3,1,2,0,3,4,5],by decide +kernel⟩

end CatLib.WZW.TypeE8
