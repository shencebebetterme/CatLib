/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:19:08 +08:00
-/
module

public import CatLib.Modular.SMatrixEquiv
public import CatLib.Modular.MignardSchauenburg.Families
public import CatLib.FusionCategory.Center.PositiveTransport

/-! # Equivalence of modular data

We match the unnormalized S-matrices and the twists by a single permutation.
For positive ribbon structures, orthogonality recovers the unit from S alone.
The resulting label equivalence can be used directly with the Verlinde and
centralizer comparisons of `SMatrixEquiv`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter BraidedFusionTrace
open scoped Classical

section General

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  (r : RibbonStructure C) (s : RibbonStructure D)

/-- One bijection of simple labels preserving the vacuum, Hopf links and twists. -/
structure ModularDataEquiv extends SMatrixEquiv k r s where
  twist : ∀ i, twistScalar k r i = twistScalar k s (labels i)

namespace ModularDataEquiv

/-- A linear braided equivalence preserving the specified twists transports
all the modular data, including the vacuum. Neither ribbon need be positive. -/
def ofPreservesTwist (E : LinearBraidedEquivalence k C D)
    (h : TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ) : ModularDataEquiv k r s where
  labels := SimpleClass.equivOfEquivalence E.equiv
  unit := (FusionRulesEquiv.ofEquivalence k E.equiv).unit
  entry i j := (E.sMatrix_map (r := r) (s := s) h i j).symm
  twist i := (E.twistScalar_map (r := r) (s := s) h i).symm

def refl : ModularDataEquiv k r r where
  labels := Equiv.refl _
  unit := rfl
  entry _ _ := rfl
  twist _ := rfl

variable {k r s} (e : ModularDataEquiv k r s)

include e in
/-- Forget the distinguished unit in a label equivalence. -/
theorem haveSameModularData : TensorCategory.HaveSameModularData k r.θ s.θ :=
  ⟨r.premodular k, s.premodular k, e.labels, fun i j => (e.entry i j).symm,
    fun i => (e.twist i).symm⟩

def symm : ModularDataEquiv k s r where
  labels := e.labels.symm
  unit := e.labels.symm_apply_eq.mpr e.unit.symm
  entry i j := by rw [e.entry, e.labels.apply_symm_apply, e.labels.apply_symm_apply]
  twist i := by rw [e.twist, e.labels.apply_symm_apply]

def trans {E : Type*} [Category* E] [BraidedFusionCategory k E] {t : RibbonStructure E}
    (f : ModularDataEquiv k s t) : ModularDataEquiv k r t where
  labels := e.labels.trans f.labels
  unit := by simp only [Equiv.trans_apply, e.unit, f.unit]
  entry i j := (e.entry i j).trans (f.entry _ _)
  twist i := (e.twist i).trans (f.twist _)

end ModularDataEquiv
end General

variable {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
  {r : RibbonStructure C} {s : RibbonStructure D}

/-- A vacuum-preserving match of S-matrices carries positivity in either direction. -/
theorem SMatrixEquiv.positive (e : SMatrixEquiv ℂ r s) (h : PositiveRibbon r) :
    PositiveRibbon s := by
  apply (positiveRibbon_iff s).mpr
  intro j
  obtain ⟨i,rfl⟩ := e.labels.surjective j
  obtain ⟨a,ha,b⟩ := (positiveRibbon_iff r).mp h i
  exact ⟨a,ha,(e.dimension i).symm.trans b⟩

/-- Each entry in the vacuum row is positive. Every other row is orthogonal to
that row, so it cannot be the image of a positive vacuum row. -/
theorem SMatrixEquiv.unit_of_positive (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (hm : s.IsModular ℂ) (e : SimpleClass C ≃ SimpleClass D)
    (h : ∀ i j, r.sMatrix ℂ i j = s.sMatrix ℂ (e i) (e j)) :
    e (fusionUnitClass ℂ) = fusionUnitClass ℂ := by
  let := SimpleClass.fintype ℂ D
  have row (a : SimpleClass D) :
      s.sMatrix ℂ (e (fusionUnitClass ℂ)) a = (fusionFPDim ℂ (e.symm a).rep : ℂ) := by
    obtain ⟨i, rfl⟩ := e.surjective a
    rw [← h, sMatrix_vacuum_over, e.symm_apply_apply]
    exact hr i
  have nz : (0 : ℝ) < ∑ a : SimpleClass D,
      fusionFPDim ℂ (e.symm a).rep * fusionFPDim ℂ a.rep :=
    Finset.sum_pos (fun _ _ => mul_pos (fusionFPDim_rep_pos ℂ _) (fusionFPDim_rep_pos ℂ _))
      ⟨fusionUnitClass ℂ, Finset.mem_univ _⟩
  by_contra ne
  have hh := sMatrix_orthogonality_over ℂ s hm (e (fusionUnitClass ℂ)) (fusionUnitClass ℂ)
  rw [fusionDualClass_unit, ite_eq_right ne] at hh
  apply nz.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, Complex.ofReal_sum, ← hh]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_mul, row, sMatrix_vacuum_over]
  exact congrArg (_ * ·) (hs a).symm

/-- In the positive modular case there is no need to mark the vacuum separately. -/
def ModularDataEquiv.ofPositive (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (hm : s.IsModular ℂ) (e : SimpleClass C ≃ SimpleClass D)
    (h : ∀ i j, r.sMatrix ℂ i j = s.sMatrix ℂ (e i) (e j))
    (t : ∀ i, twistScalar ℂ r i = twistScalar ℂ s (e i)) : ModularDataEquiv ℂ r s :=
  ⟨⟨e, SMatrixEquiv.unit_of_positive hr hs hm e h, h⟩, t⟩

/-- For positive twists and a modular target, the unmarked matrix
criterion recovers a label equivalence preserving the vacuum. -/
theorem haveSameModularData_iff (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (hm : s.IsModular ℂ) :
    TensorCategory.HaveSameModularData ℂ r.θ s.θ ↔ Nonempty (ModularDataEquiv ℂ r s) := by
  constructor
  · rintro ⟨_, _, f, a, b⟩
    exact ⟨ModularDataEquiv.ofPositive hr hs hm f (fun i j => (a i j).symm) (fun i => (b i).symm)⟩
  · rintro ⟨e⟩
    exact e.haveSameModularData

/-- A linear braided equivalence preserves both positive modular data. -/
def FusionCenter.PositiveRibbon.modularDataEquiv (hr : PositiveRibbon r)
    (hs : PositiveRibbon s) (E : LinearBraidedEquivalence ℂ C D) : ModularDataEquiv ℂ r s :=
  ModularDataEquiv.ofPreservesTwist ℂ r s E (hr.map_app hs _ E.equiv.fullyFaithfulFunctor)

end CatLib
