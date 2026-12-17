/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:02:27 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.SmallForm
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Data.Rat.Encodable

/-! # A countable field of definition for finite Hopf data

The coordinates of the structure maps and of any chosen vector generate a
finitely generated subfield of the original characteristic-zero field. In
particular it is countable even when the ambient field cannot embed in ℂ.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Coalgebra HopfAlgebra Cardinal
open scoped TensorProduct Cardinal
variable {K H ι : Type*} [Field K] [CharZero K] [Ring H] [HopfAlgebra K H] [Fintype ι]
    (b : Basis ι K H) (t : H)

/-- A finite list of coefficients suffices, including those of an arbitrary
prescribed vector such as a normalized integral. -/
theorem exists_field_of_definition : ∃ E : IntermediateField ℚ K, E.FG ∧ Countable E ∧
    DefinedOver E b ∧ t ∈ Submodule.span E (Set.range b) := by
  classical
  let J := ι ⊕ ι × ι × ι ⊕ ι ⊕ ι × (ι × ι) ⊕ ι × ι ⊕ ι
  let data : J → K := Sum.elim (fun i => b.repr 1 i) <| Sum.elim
    (fun p => b.repr (b p.1 * b p.2.1) p.2.2) <| Sum.elim (fun i => counit (R := K) (b i)) <|
    Sum.elim (fun p => (b.tensorProduct b).repr (comul (R := K) (b p.1)) p.2) <|
    Sum.elim (fun p => b.repr (antipode K (b p.1)) p.2) (fun i => b.repr t i)
  let E := IntermediateField.adjoin ℚ (Set.range data)
  have small : Countable E := by
    apply Cardinal.mk_le_aleph0_iff.mp
    have h := IntermediateField.lift_cardinalMk_adjoin_le ℚ (Set.range data)
    exact (Cardinal.lift_uzero _ ▸ h).trans (sup_le (sup_le
      (by simpa only [lift_le_aleph0] using (Cardinal.mk_le_aleph0 (α := ℚ)))
      (by simp)) le_rfl)
  have mem (i : J) : data i ∈ Set.range (algebraMap E K) :=
    ⟨⟨data i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩,rfl⟩
  refine ⟨E,IntermediateField.fg_adjoin_of_finite (Set.finite_range data),small,?_,?_⟩
  · refine ⟨(b.mem_span_iff_repr_mem E 1).mpr (fun i => mem (.inl i)),?_,?_,?_,?_⟩
    · intro i j
      exact (b.mem_span_iff_repr_mem E _).mpr fun l => mem (.inr (.inl (i,j,l)))
    · intro i
      exact mem (.inr (.inr (.inl i)))
    · intro i
      exact ((b.tensorProduct b).mem_span_iff_repr_mem E _).mpr fun p => mem (.inr (.inr (.inr (.inl (i,p)))))
    · intro i
      exact (b.mem_span_iff_repr_mem E _).mpr fun j => mem (.inr (.inr (.inr (.inr (.inl (i,j))))))
  · exact (b.mem_span_iff_repr_mem E _).mpr fun i => mem (.inr (.inr (.inr (.inr (.inr i)))))

end CatLib.ScalarDescent
