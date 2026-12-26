/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.Spherical
public import Canon.Other.Proofs.Lemmas.Category.Center.Semisimple
public import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section
/-! # Spherical fusion categories are finite semisimple spherical categories -/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe w v u i

variable (k : Type w) [Field k]

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFusionCategory k C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

include k in
/-- In a pivotal fusion category a morphism all whose composites have trace zero vanishes. -/
theorem isNondegenerateSpherical_of_isFusionCategory : IsNondegenerateSpherical C := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory (k := k)
  have := simple_unit k (C := C)
  intro X Y f hf
  refine (isSplittingFamily_simpleRep k).eq_zero_of_forall_comp_eq_zero f fun s u => ?_
  by_contra h
  have := epi_of_nonzero_to_simple h
  obtain ⟨v, hv⟩ := exists_section_of_simple (f ≫ u)
  have htr : catTrace (𝟙 s.rep) = 0 := by
    rw [← hv, catTrace_comp_comm, Category.assoc, catTrace_comp_comm]
    exact hf (u ≫ v)
  exact qdim_ne_zero (k := k) s.rep (id_nonzero _)
    (by rw [qdim, ← catTrace_id, htr, endScalar_eq_iff, zero_smul])

end Canon
