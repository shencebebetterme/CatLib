/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proof that the global dimension of a fusion category is a totally positive algebraic integer of
the real cyclotomic subfield.
-/
public import CatLib.NumberTheory.Cyclotomic.Maximal
public import CatLib.FusionCategory.SphericalCover.Fusion
public import CatLib.TensorCategory.GlobalDimPositive.Laws

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# The global dimension is a totally positive cyclotomic integer: proof

The theorem `CatLib.TensorCategory.globalDim_mem_maxCyclotomicReal_proved` is assembled from four results on
a fusion category `C` over an algebraically closed field of characteristic zero, none of which
uses a pivotal structure on `C`:

* the global dimension is the sum of the products `d₊ d₋` for any isomorphisms of the simple
  objects with their double duals (`CatLib.TensorCategory.globalDim_eq_sum_squaredNormOf`);
* each product is a root of a monic integer polynomial whose complex roots are nonnegative
  real numbers (`CatLib.TensorCategory.exists_monic_aeval_squaredNormOf_out`) and is not zero, which gives
  integrality and total positivity of the sum (`CatLib.TensorCategory.isTotallyPositive_globalDim`);
* the global dimension lies in the maximal cyclotomic subfield
  (`CatLib.TensorCategory.SphericalCover.globalDim_mem_maxCyclotomic`), through the spherical cover of `C`
  and the modularity of the Drinfeld centre of a spherical fusion category;
* a totally positive element of the maximal cyclotomic subfield is fixed by complex
  conjugation (`cyclotomicConj.apply_eq_self_of_conj_eq`).
-/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u

/-- The global dimension of a fusion category over an algebraically closed field of
characteristic zero lies in the real subfield of the maximal cyclotomic subfield, is an
algebraic integer, is totally positive, and is the sum of the squared norms computed with any
isomorphisms of the simple objects with their double duals.

Route: the source deduces the statement from [ENO, Remark 3.1], the passage from a fusion
category to a spherical one, its pivotalization, and [ENO, Corollary 8.53], cyclotomic
integrality of dimensions in a pivotal fusion category. Remark 3.1 is replaced by the spherical
cover `CatLib.TensorCategory.SphericalCover`: it is a spherical fusion category
(`CatLib.TensorCategory.SphericalCover.isFusion`) of twice the global dimension
(`CatLib.TensorCategory.SphericalCover.globalDim_eq_two_mul`). Corollary 8.53 is replaced by
`CatLib.TensorCategory.SphericalCover.globalDim_mem_maxCyclotomic`: the dimension of a spherical fusion
category is a Gauss sum of its Drinfeld centre, which is modular (Müger;
`CatLib.TensorCategory.Center.gaussSum_pivotalTwist_one`,
`CatLib.TensorCategory.Center.isModular_pivotalTwist`), and the Gauss sums of a pre-modular category
are cyclotomic (`CatLib.TensorCategory.IsPremodular.gaussSum_mem_maxCyclotomic`). Departures: the objects of
the cover are the two-sided duals on which the two traces agree, not the pairs of an object and
an isomorphism with its double dual whose square is the canonical isomorphism with the fourth
dual, which is not constructed; cyclotomicity is proved for the sum and not for each squared
norm; integrality and total positivity (`CatLib.TensorCategory.isTotallyPositive_globalDim`) come from
`CatLib.TensorCategory.exists_monic_aeval_squaredNormOf_out`, each squared norm being a nonzero root of a
monic integer polynomial whose complex roots are nonnegative real numbers, and
`MinpolyRoots.forall_root_add`; independence of the isomorphisms is
`CatLib.TensorCategory.globalDim_eq_sum_squaredNormOf`; an element of the maximal cyclotomic subfield that
is totally positive is fixed by complex conjugation by
`cyclotomicConj.apply_eq_self_of_conj_eq`. -/
theorem globalDim_mem_maxCyclotomicReal_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [AdmitsFusion k C] :
    globalDim k C ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (globalDim k C) ∧
      IsTotallyPositiveAlgebraic (globalDim k C) ∧
      ∀ ψ : ∀ a : SimpleClass C, a.rep ≅ ((a.rep)ᘁ)ᘁ,
        ∑ᶠ a : SimpleClass C, squaredNormOfIso k (ψ a) = globalDim k C := by
  classical
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  -- integrality: each scalar `d₊ d₋` is a root of a monic integer polynomial
  have hint : IsIntegral ℤ (globalDim k C) := by
    let ψ₀ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C) := fun a =>
      (nonempty_iso_rightDual_rightDual k a.rep).some
    rw [globalDim_eq_sum_squaredNormOf k C ψ₀]
    refine IsIntegral.sum _ fun a _ => ?_
    obtain ⟨P, hP, hroot, -⟩ := exists_monic_aeval_squaredNormOf_out k C ψ₀ a
    exact ⟨P, hP, hroot⟩
  have hpos : IsTotallyPositiveAlgebraic (globalDim k C) := isTotallyPositive_globalDim k C
  -- the global dimension is cyclotomic, and real since it is totally positive
  have hmem : globalDim k C ∈ maxCyclotomic k := SphericalCover.globalDim_mem_maxCyclotomic k
  refine ⟨?_, hint, hpos, fun ψ => ?_⟩
  · exact hpos.mem_maxCyclotomicReal hmem
  · rw [finsum_eq_sum_of_fintype]
    exact (globalDim_eq_sum_squaredNormOf k C ψ).symm

end CatLib.TensorCategory
