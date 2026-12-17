/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:23:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.TableComparison
public import CatLib.AlgebraicGeometry.RationalDensity
public import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-! # Spreading finite Hopf data and collecting algebraic constants

A single finitely generated coefficient ring suffices for all structure
maps and an additional vector. Conversely, finitely many algebraic
structure constants generate a number field inside the original field.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- Slots for unit, product, counit, coproduct and antipode respectively. -/
abbrev Slots (ι : Type*) := ι ⊕ ι × ι × ι ⊕ ι ⊕ ι × ι × ι ⊕ ι × ι

variable {k H ι : Type*} [Field k] [Ring H] [HopfAlgebra k H] (b : Basis ι k H)

/-- All Hopf structure constants in a single indexed family. -/
def constants : Slots ι → k :=
  let x := BialgebraTable.ofBasis b
  Sum.elim x.unit <| Sum.elim (fun p => x.mul p.1 p.2.1 p.2.2) <|
    Sum.elim x.counit <| Sum.elim (fun p => x.comul p.1 p.2.1 p.2.2)
      (fun p => b.repr (antipode k (b p.1)) p.2)

theorem definedOver_of_constants (R : Type*) [CommRing R] [IsDomain R] [Algebra R k]
    [IsTorsionFree R k] [Algebra R H] [IsScalarTower R k H]
    (h : ∀ s, constants b s ∈ Set.range (algebraMap R k)) : DefinedOver R b where
  unit_mem := (b.mem_span_iff_repr_mem R _).mpr fun i => h (.inl i)
  mul_mem i j := (b.mem_span_iff_repr_mem R _).mpr fun l => h (.inr (.inl (i,j,l)))
  counit_mem i := h (.inr (.inr (.inl i)))
  comul_mem i := ((b.tensorProduct b).mem_span_iff_repr_mem R _).mpr fun ⟨j,l⟩ =>
    h (.inr (.inr (.inr (.inl (i,j,l)))))
  antipode_mem i := (b.mem_span_iff_repr_mem R _).mpr fun l =>
    h (.inr (.inr (.inr (.inr (i,l)))))

/-- Include the coordinates of a chosen vector, such as a normalized integral. -/
theorem exists_coefficient_ring [Finite ι] (K : Type*) [Field K] [Algebra K k] (t : H) :
    ∃ S : Subalgebra K k, Algebra.FiniteType K S ∧ DefinedOver S b ∧
      t ∈ Submodule.span S (Set.range b) := by
  let X := Set.range (constants b) ∪ Set.range (b.repr t)
  let S := Algebra.adjoin K X
  have h (x : k) (hx : x ∈ X) : x ∈ Set.range (algebraMap S k) :=
    ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩
  refine ⟨S, Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _)),
    definedOver_of_constants b S (fun i => h _ (.inl (Set.mem_range_self i))), ?_⟩
  exact (b.mem_span_iff_repr_mem S _).mpr fun i => h _ (.inr (Set.mem_range_self i))

theorem exists_numberField_of_constants [Finite ι] [CharZero k]
    (h : ∀ i, IsIntegral ℚ (constants b i)) :
    ∃ E : IntermediateField ℚ k, NumberField E ∧ DefinedOver E b := by
  let E := IntermediateField.adjoin ℚ (Set.range (constants b))
  have fd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact h i)
  refine ⟨E, {to_finiteDimensional := fd}, definedOver_of_constants b E ?_⟩
  exact fun i => ⟨⟨_, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩,rfl⟩

section Specialization
variable {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A] [Algebra R k]
  (c : Basis ι R A) (e : (k ⊗[R] A) ≃ₐc[k] H)

/-- After scalar extension and transport the new constants are the images
of the original constants, including the antipode. -/
theorem constants_mem_range (s : Slots ι) :
    constants ((c.baseChange k).map e.toLinearEquiv) s ∈ Set.range (algebraMap R k) := by
  unfold constants
  rw [table_map_equiv, BialgebraTable.ofBasis_baseChange]
  rcases s with i | ⟨i,j,l⟩ | i | ⟨i,j,l⟩ | ⟨i,j⟩
  · exact Set.mem_range_self _
  · exact Set.mem_range_self _
  · exact Set.mem_range_self _
  · exact Set.mem_range_self _
  · exact ⟨_, (antipode_map_equiv (c.baseChange k) e i j).trans
      (BialgebraTable.baseChange_antipode k c i j) |>.symm⟩

theorem exists_numberField_of_specialization [Fintype ι] [DecidableEq ι] [CharZero k]
    (h : ∀ r : R, IsIntegral ℚ (algebraMap R k r))
    (ht : BialgebraTable.Equivalent (BialgebraTable.ofBasis b)
      ((BialgebraTable.ofBasis c).map (algebraMap R k))) :
    ∃ E : IntermediateField ℚ k, NumberField E ∧ ∃ b' : Basis ι k H, DefinedOver E b' := by
  rw [← BialgebraTable.ofBasis_baseChange, BialgebraTable.equivalent_iff b (c.baseChange k)] at ht
  obtain ⟨e⟩ := ht
  let b' := (c.baseChange k).map e.symm.toLinearEquiv
  have ha (s : Slots ι) : IsIntegral ℚ (constants b' s) := by
    obtain ⟨r, hr⟩ := constants_mem_range c e.symm s
    exact hr ▸ h r
  obtain ⟨E, nf, d⟩ := exists_numberField_of_constants b' ha
  exact ⟨E, nf, b', d⟩

end Specialization
end CatLib.ScalarDescent
