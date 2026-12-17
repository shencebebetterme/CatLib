/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:14:31 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Table
public import CatLib.Models.TambaraYamagami.Ring
public import CatLib.FusionRing.Table.Spectral

/-! # Frobenius–Perron dimensions of Tambara–Yamagami tables

The positive character identifies the dimensions with CatLib's spectral radii
for every ordering of the labels.
-/

@[expose] public section
namespace CatLib.TambaraYamagami

variable {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A] {n : ℕ}
variable (e : Fin n ≃ Label A)

/-- Each row of the fusion table acts on the dimension vector by its simple dimension. -/
theorem dimensionCharacter : (table e).DimensionCharacter (fun i => dimension A (e i)) where
  positive i := by
    cases e i with
    | grp a => simp
    | duality => exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  map_mul i j := by
    let term (x y z : Label A) := (fusion x y z : ℝ) * dimension A z
    change _ = ∑ k, term (e i) (e j) (e k)
    rw [e.sum_comp]
    cases e i <;> cases e j <;>
      simp [term, sum_label, Nat.cast_ite, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem fpDim_eq (i : Fin n) : (table e).fpDim i = dimension A (e i) :=
  (dimensionCharacter e).fpDim_eq i

theorem globalFPDim_eq : (table e).globalFPDim = 2 * (Fintype.card A : ℝ) := by
  rw [(dimensionCharacter e).globalFPDim_eq]
  exact (e.sum_comp (fun x => (dimension A x) ^ 2)).trans (sum_sq_dimension A)

end CatLib.TambaraYamagami
