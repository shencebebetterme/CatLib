/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:25:35 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionRing.Table.NaturalCharacter

/-! # Recognizing invertible simples in an integer dimension vector -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

omit [IsAlgClosed k] in
/-- An integer dimension vector singles out the invertible simple classes. -/
theorem tensorInvertible_iff_of_fpDim_nat (i : SimpleClass C) {m : ℕ}
    (dim : fusionFPDim k i.rep = m) : IsTensorInvertible i.rep ↔ m = 1 := by
  constructor
  · intro inv
    have h := fusionFPDim_rep_of_invertible k _ inv
    rw [dim] at h
    exact_mod_cast h
  · intro h
    exact tensorInvertible_of_fusionFPDim_sq k i (by simp [dim,h])

/-- The categorical dimensions are the coordinates of a positive character
of the displayed fusion table. -/
theorem FusionTable.DimensionCharacter.simple_dimension {n : ℕ} {t : FusionTable n}
    {d : Fin n → ℝ} (h : t.DimensionCharacter d)
    {e : Fin n ≃ SimpleClass C} (ht : categoryTable k e = t) (i : Fin n) :
    fusionFPDim k (e i).rep = d i := by
  rw [← categoryTable_fpDim k e,ht,h.fpDim_eq]

variable {n : ℕ} {t : FusionTable n} {e : Fin n ≃ SimpleClass C}

omit [IsAlgClosed k] in
/-- A nonzero entry supplies an actual simple summand map. -/
theorem FusionTable.entry_hom (ht : categoryTable k e = t) (i j l : Fin n)
    (p : t i j l ≠ 0) : ∃ f : (e l).rep ⟶ (e i).rep ⊗ (e j).rep, f ≠ 0 := by
  have pos : 0 < categoryTable k e i j l := by rw [ht]; exact Nat.pos_of_ne_zero p
  exact Module.finrank_pos_iff_exists_ne_zero.mp pos

/-- Along a row of degree one a nonzero entry identifies the full tensor product. -/
theorem FusionTable.DimensionCharacter.tensor_line {d : Fin n → ℕ}
    (h : t.DimensionCharacter (fun i => (d i : ℝ))) (ht : categoryTable k e = t)
    (i j l : Fin n) (di : d i = 1) (p : t i j l ≠ 0) :
    Nonempty ((e i).rep ⊗ (e j).rep ≅ (e l).rep) := by
  obtain ⟨f,nz⟩ := FusionTable.entry_hom k ht i j l p
  have inv := (tensorInvertible_iff_of_fpDim_nat k _ (h.simple_dimension k ht i)).mpr di
  let := inv.isEquivalence_tensorLeft
  let : Simple ((e i).rep ⊗ (e j).rep) := simple_obj (tensorLeft (e i).rep) _
  let := isIso_of_hom_simple nz
  exact ⟨(asIso f).symm⟩

end CatLib
