/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:32:10 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BraidedComparison
public import CatLib.FusionCategory.Dimension.TwoPrimeInvertible
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # Braided Burnside arguments over arbitrary fields of characteristic zero

Use the same numbered multiplication table and centralization relations
on both sides of the common form. We pull the required simple objects
back to the original category and construct the symmetric subcategory
there (EGNO 9.15.2 and 9.15.7).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k l : Type} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]
    {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory k C] [BraidedFusionCategory l D]

namespace CommonBraidedForm
variable (r : CommonBraidedForm k l C D)
include r

omit [IsAlgClosed k] [IsAlgClosed l] in
theorem table {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    categoryTable k e = categoryTable l (e.trans r.labels) :=
  funext fun i => funext fun j => funext fun t => r.multiplicity (e i) (e j) (e t)

theorem globalFPDim : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) l := by
  let := SimpleClass.fintype k C
  let e := (Fintype.equivFin (SimpleClass C)).symm
  rw [← categoryTable_globalFPDim k e, r.table, categoryTable_globalFPDim]

theorem fpDim (i : SimpleClass C) :
    fusionFPDim k i.rep = fusionFPDim l (r.labels i).rep := by
  let := SimpleClass.fintype k C
  let e := (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [← categoryTable_fpDim k e, r.table, categoryTable_fpDim]
  rfl

theorem integral (h : IsIntegralFusion (C := C) k) : IsIntegralFusion (C := D) l := by
  let := SimpleClass.fintype l D
  have simple (j : SimpleClass D) : ∃ n : ℤ, fusionFPDim l j.rep = n := by
    obtain ⟨i,rfl⟩ := r.labels.surjective j
    rw [← r.fpDim]
    exact h _
  choose d hd using simple
  intro X
  refine ⟨∑ j : SimpleClass D, (Module.finrank l (j.rep ⟶ X) : ℤ) * d j,?_⟩
  rw [fusionFPDim_sum_simples]
  simp [hd]

theorem invertible_iff (i : SimpleClass C) :
    IsTensorInvertible i.rep ↔ IsTensorInvertible (r.labels i).rep := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype l D
  constructor
  · intro h
    apply tensorInvertible_of_fusionFPDim_sq l
    rw [← r.fpDim, fusionFPDim_rep_of_invertible k i h, one_pow]
  · intro h
    apply tensorInvertible_of_fusionFPDim_sq k
    rw [r.fpDim, fusionFPDim_rep_of_invertible l _ h, one_pow]

end CommonBraidedForm

variable (k) [CharZero k]

/-- EGNO 9.15.2 without any choice of ribbon structure. -/
theorem exists_symmetric_of_prime_power_simple_of_charZero
    (nd : IsMugerNondegenerate C) (integral : IsIntegralFusion (C := C) k)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (i : SimpleClass C) (hi : fusionFPDim k i.rep = (p^e : ℕ)) :
    ∃ S : ClosedSimpleClasses k C, ClosedSimpleClasses.trivial k < S ∧ S ≤ S.centralizer := by
  obtain ⟨D,c,f,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  obtain ⟨S,large,sym⟩ := exists_symmetric_of_prime_power_simple
    (r.nondegenerate_iff.mp nd) (r.integral integral) hp he (r.labels i) ((r.fpDim i).symm.trans hi)
  have ne : ∃ j : SimpleClass D, S.mem j ∧ j ≠ fusionUnitClass ℂ := by
    by_contra! h
    exact large.not_ge (fun j hj => h j hj)
  obtain ⟨j,hj,nu⟩ := ne
  obtain ⟨v,rfl⟩ := r.labels.surjective j
  have self : Centralizes (r.labels v).rep (r.labels v).rep :=
    sym hj _ ((S.simple_rep _).mpr hj)
  let := SimpleClass.fintype k C
  exact exists_symmetric_of_centralizes_self v
    (fun e => nu ((congrArg r.labels e).trans r.unit)) ((r.centralizes v v).mpr self)

/-- EGNO 9.15.7. A nontrivial integral nondegenerate category in two-prime
dimension has a nontrivial invertible simple object. -/
theorem exists_invertible_of_two_prime_dimension_of_charZero
    (nd : IsMugerNondegenerate C) (integral : IsIntegralFusion (C := C) k)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 1 < p ^ a * q ^ b)
    (total : fusionGlobalFPDim (C := C) k = (p ^ a * q ^ b : ℕ)) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass k ∧ IsTensorInvertible i.rep := by
  obtain ⟨D,c,f,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  obtain ⟨j,nu,inv⟩ := exists_invertible_of_two_prime_dimension
    (r.nondegenerate_iff.mp nd) (r.integral integral) hp hq large (r.globalFPDim.symm.trans total)
  obtain ⟨i,rfl⟩ := r.labels.surjective j
  exact ⟨i,fun e => nu ((congrArg r.labels e).trans r.unit),(r.invertible_iff i).mpr inv⟩

end CatLib
