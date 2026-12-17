/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:56:09 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.FPDim
public import CatLib.TensorCategory.Reconstruction.Quasi.Recovery
public import CatLib.TensorCategory.RegularImage

/-! # The dimension of a quasi-Hopf representation category (EGNO Example 6.1.9)

For any quasi-fiber functor the projective that corepresents it has the
multiplicities of the regular object. Its fiber identifies with the entire
endomorphism algebra by evaluation on the universal vector.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory GrothendieckRing
universe u v

namespace QuasiFiberStructure

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FiniteTensorCategory k C] {F : C ⥤ ModuleCat.{u} k} (J : QuasiFiberStructure k F)

include J in
/-- The Frobenius–Perron dimension of a finite tensor category with a quasi-fiber
functor equals the dimension of the algebra of its natural endomorphisms. -/
theorem globalFPDim_eq_finrank_end :
    FiniteTensorCategory.globalFPDim k C = (Module.finrank k (End F) : ℝ) := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.preservesFiniteColimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  obtain ⟨T, ht, e, he⟩ := FiniteAbelianCategory.vectorFunctor_represented_by_projective k F
  let a := LinearEquiv.ofBijective _ (endEvaluation_bijective F e he)
  have rank (X : C) :
      GrothendieckRing.dimensionCharacter k (of X) = (Module.finrank k (F.obj X) : ℝ) :=
    (J.finrank_eq_fpDim X).symm
  rw [QuasiTensorStructure.global_dimension_sum k P, a.finrank_eq, ← rank,
    ← QuasiTensorStructure.projective_dimension k P T]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rank i.rep, (e i.rep).finrank_eq]

end QuasiFiberStructure

namespace QuasiAntipode

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
    {Q : QuasiBialgebra k H} (s : QuasiAntipode Q) (hS : Function.Bijective s.S)

/-- Both dual actions and finite abelianness packaged for the global dimension of §6.1. -/
abbrev finiteTensorCategory : FiniteTensorCategory k (FiniteModuleRep k H) := by
  letI := Q.monoidalCategory
  letI := Q.monoidalPreadditive
  letI := s.rigidCategory hS
  letI := s.isTensorCategory hS
  letI := FiniteModuleRep.finiteAbelianOfLarge k H
  exact FiniteTensorCategory.ofExisting k _

/-- EGNO 6.1.9. Over the book's algebraically closed field, the global FP dimension
of the finite-dimensional representations of a finite-dimensional quasi-Hopf
algebra is the vector space dimension of the algebra. -/
theorem globalFPDim_eq_finrank [IsAlgClosed k] :
    letI := s.finiteTensorCategory hS
    FiniteTensorCategory.globalFPDim k (FiniteModuleRep k H) = (Module.finrank k H : ℝ) := by
  let := s.finiteTensorCategory hS
  have j : QuasiFiberStructure k (FiniteModuleRep.forget k H) := Q.quasiFiberStructure
  exact j.globalFPDim_eq_finrank_end.trans
    (congrArg Nat.cast (FiniteModuleRep.endAlgEquivOfLarge k H).toLinearEquiv.finrank_eq.symm)

end QuasiAntipode
end CatLib
