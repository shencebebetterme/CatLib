/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:16:10 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Join
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.FusionCategory.Pointed.Rank

/-! # An index bound for fusion subcategories that are atoms

An atom of the braided subcategory lattice which first occurs on
adjoining another subcategory has FP dimension at most that of the
subcategory adjoined. In particular, adjoining a subcategory of FP
dimension at most two cannot introduce a new nonpointed atom.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory
open scoped Classical
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

/-- The contribution of a noninvertible simple and the tensor unit. -/
theorem two_lt_fpDim_of_nonpointed {T : ClosedSimpleClasses k C}
    (np : ¬ T ≤ invertibles k C) : 2 < T.fpDim := by
  obtain ⟨i,hi,n⟩ := Set.not_subset.mp
    (show ¬ (T : Set (SimpleClass C)) ⊆ invertibles k C from np)
  let u := fusionUnitClass (C := C) k
  have d : i ≠ u := fun e => n (e ▸ (invertibles k C).unit)
  have l : 1 < fusionFPDim k i.rep ^ 2 := lt_of_le_of_ne (one_le_fusionFPDim_sq k i)
    (fun e => n (tensorInvertible_of_fusionFPDim_sq k i e.symm))
  rw [T.fpDim_eq_sum]
  calc
    2 < fusionFPDim k i.rep ^ 2 + fusionFPDim k u.rep ^ 2 := by
      linarith [one_le_fusionFPDim_sq k u]
    _ = ∑ j ∈ ({i,u} : Finset (SimpleClass C)), fusionFPDim k j.rep ^ 2 :=
      by rw [Finset.sum_pair d]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_insert.mp hj with e|e
      · exact e ▸ hi
      exact (Finset.mem_singleton.mp e) ▸ T.unit

section Braided

variable [BraidedCategory C] {A B D : ClosedSimpleClasses k C}

theorem fpDim_le_of_atom_le_sup (a : IsAtom B) (l : B ≤ A ⊔ D) (n : ¬ B ≤ A) :
    B.fpDim ≤ D.fpDim := by
  let := BraidedFusionCategory.ofExisting k C
  have e : A ⊓ B = ⊥ := a.2 _ (lt_of_le_of_ne inf_le_right fun h => n (h.ge.trans inf_le_left))
  apply le_of_mul_le_mul_left _ (fpDim_pos A)
  rw [fpDim_mul_eq_sup_mul_inf,fpDim_mul_eq_sup_mul_inf A D,e]
  exact mul_le_mul (strictMono_fpDim.monotone (sup_le le_sup_left l))
    (strictMono_fpDim.monotone bot_le) (fpDim_pos _).le (fpDim_pos _).le

theorem nonpointed_atom_le_sup_iff (a : IsAtom B) (np : ¬ B ≤ invertibles k C)
    (d : D.fpDim ≤ 2) : B ≤ A ⊔ D ↔ B ≤ A :=
  ⟨fun l => by_contra fun n =>
    (two_lt_fpDim_of_nonpointed np).not_ge ((fpDim_le_of_atom_le_sup a l n).trans d),
    fun h => h.trans le_sup_left⟩

end Braided
end CatLib.ClosedSimpleClasses
