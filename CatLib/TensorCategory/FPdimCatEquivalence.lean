/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Frobenius–Perron dimension of a fusion category is invariant under tensor equivalence.
-/
public import CatLib.TensorCategory.Equivalence.Simples
public import CatLib.TensorCategory.FPdimValues

@[expose] public section
open CatLib
/-!
# Tensor equivalent fusion categories have the same Frobenius–Perron dimension

A tensor equivalence between two fusion categories, whose objects and morphisms may lie in
different universes, induces a bijection between their isomorphism classes of simple objects
and, being an exact monoidal functor, preserves the Frobenius–Perron dimensions of objects.
Hence the two categories have the same Frobenius–Perron dimension
(`CatLib.TensorCategory.FPdimCat_eq_of_isTensorEquivalent`).
-/

universe w v u u₂ v₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [AdmitsFusion k C]

/-- Tensor equivalent fusion categories have the same Frobenius–Perron dimension. -/
theorem FPdimCat_eq_of_isTensorEquivalent {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [AdmitsFusion k D] (e : IsTensorEquivalent k C D) :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := e
  unfold fusionGlobalFPDim
  rw [← finsum_comp_equiv (SimpleClass.equivOfEquivalence F.asEquivalence)]
  refine finsum_congr fun a => ?_
  let i := SimpleClass.mapRepIso F a
  have h : FPdim (SimpleClass.equivOfEquivalence F.asEquivalence a).rep = FPdim a.rep :=
    (FrobeniusPerron.FPdim_eq_of_iso i).trans (FrobeniusPerron.FPdim_map_obj k k F a.rep)
  exact congrArg (· ^ 2) h.symm

end CatLib.TensorCategory
