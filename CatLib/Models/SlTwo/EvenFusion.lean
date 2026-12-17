/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:46:18 +08:00
-/
module

public import CatLib.FusionRing.Table.Restriction
public import CatLib.Models.SlTwo.Table
public import CatLib.Models.SlTwo.EvenSector

/-! # The based subring of even sl₂ weights at arbitrary level -/

@[expose] public section
namespace CatLib.SlTwo

/-- The i-th even weight is 2i, including the top weight exactly at even level. -/
def evenWeight (k : ℕ) : Fin (k / 2 + 1) ↪ Weight k where
  toFun i := ⟨2 * i.val, by omega⟩
  inj' := by intro i j h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

theorem mem_evenWeight_image {k : ℕ} {x : Weight k} :
    x ∈ Finset.univ.map (evenWeight k) ↔ Even x.val := by
  constructor
  · rintro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
    exact ⟨i.val, by simp [evenWeight, two_mul]⟩
  · rintro ⟨j, hj⟩
    exact Finset.mem_map.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext (by simpa [evenWeight, two_mul] using hj.symm)⟩

theorem evenWeight_closed (k : ℕ) : (table k).Closed 0 id (Finset.univ.map (evenWeight k)) :=
  ⟨mem_evenWeight_image.mpr ⟨0, rfl⟩, fun _ h => h, fun _ hi _ hj _ h =>
    mem_evenWeight_image.mpr (even_output (mem_evenWeight_image.mp hi) (mem_evenWeight_image.mp hj) h)⟩

/-- Adjoint fusion coefficients in the order 0,2,4,… . -/
abbrev evenTable (k : ℕ) := (table k).restrict (evenWeight k)

theorem evenTable_laws (k : ℕ) : (evenTable k).Laws 0 id :=
  (table_laws k).restrict (evenWeight_closed k) rfl (fun _ => rfl)

theorem evenTable_fpDim (k : ℕ) (i : Fin (k / 2 + 1)) :
    (evenTable k).fpDim i = qdim k (evenWeight k i) :=
  ((dimensionCharacter k).restrict (evenWeight_closed k)).fpDim_eq i

/-- At odd level the even sector has half the global FP dimension of the full category. -/
theorem evenTable_globalFPDim (n : ℕ) :
    (evenTable (2*n+1)).globalFPDim = (table (2*n+1)).globalFPDim / 2 := by
  let k := 2*n+1
  have he : Finset.univ.map (evenWeight k) = evenWeights n := by
    ext x
    exact mem_evenWeight_image.trans mem_evenWeights_iff.symm
  rw [((dimensionCharacter k).restrict (evenWeight_closed k)).globalFPDim_eq]
  change (∑ i, qdim k (evenWeight k i) ^ 2) = _
  rw [← Finset.sum_map (f := fun x => qdim k x ^ 2), he, adjoint_sum_qdim_sq, globalFPDim_eq]
  ring

end CatLib.SlTwo
