/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 04:07:33 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.Recoupling
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Valuation rings and reduction of fusion presentations

A finitely generated coefficient model at `p` exists exactly when the
presentation is defined over a valuation subring of residue characteristic
`p`. In one direction dominate a localization at a prime over `p`. In the
other, keep finitely many coefficients in the valuation ring and take a
closed point of the resulting special fiber.

The valuation is allowed to vary. This does not prescribe an embedding
into a particular algebraic closure of the p-adic numbers. Compare
Etingof and Gelaki, *Reductions of tensor categories modulo primes*, §2.
-/

@[expose] public section
namespace CatLib
open IsLocalRing
variable {k : Type} [Field k] {p : ℕ}

/-- A coefficient ring maps to a field of characteristic `p` only if `p`
is a nonunit. -/
theorem nonunit_of_residue_map {R L : Type*} [CommRing R] [Field L] [CharP L p]
    (f : R →+* L) : ¬ IsUnit (p : R) := by
  intro u
  exact (u.map f).ne_zero (by rw [map_natCast,CharP.cast_eq_zero L p])

/-- A subring in which `p` is a nonunit is contained in some valuation
subring of the ambient field with residue characteristic `p`. -/
theorem exists_valuation_of_nonunit (A : Subring k) (hp : p.Prime) (h : ¬ IsUnit (p : A)) :
    ∃ V : ValuationSubring k, A ≤ V.toSubring ∧ CharP (ResidueField V) p := by
  obtain ⟨V,sub,mem⟩ := (Ideal.span {(p : A)}).image_subset_nonunits_valuationSubring
    (mt Ideal.span_singleton_eq_top.mp h)
  have n : (p : k) ∈ V.nonunits :=
    mem ⟨p,Ideal.subset_span (Set.mem_singleton _),map_natCast A.subtype p⟩
  refine ⟨V,sub,(CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  rw [← map_natCast (residue V),residue_eq_zero_iff,← V.coe_mem_nonunits_iff]
  simpa using n

namespace FusionMultiplicity.Rules.RigidForm
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M}

/-- Finite generation may be imposed after choosing a coefficient subring
with a residue map. The original ring and residue field may both be infinite. -/
theorem canSpecialize_of_subring (A : Subring k) (Q : N.RigidForm A) {L : Type*}
    [Field L] [CharP L p] (f : A →+* L) (hp : p.Prime) :
    (Q.map A.subtype).CanSpecialize p := by
  let U := subalgebraOfSubring A
  have hi (a : I) :
      (A.subtype (Q.data.F a (Q.dual a) a a N.vacuum N.vacuum))⁻¹ ∈ U := by
    obtain ⟨y,eq⟩ := (Q.invertible a).exists_right_inv
    have e := congrArg A.subtype eq
    rw [map_mul,map_one] at e
    rw [← eq_inv_of_mul_eq_one_right e]
    exact y.property
  obtain ⟨T,fg,P,e,sub⟩ := (Q.map A.subtype).exists_finiteType_model_in U
    (fun a b c d x y => (Q.data.F a b c d x y).property)
    (fun a b c d x y => (Q.data.G a b c d x y).property) hi
  let g := f.comp (Subring.inclusion (show T.toSubring ≤ A from sub))
  obtain ⟨K,field,fin,ch,⟨r⟩⟩ := finite_residue_of_nonunit T hp
    (nonunit_of_residue_map (p := p) g)
  exact ⟨T,fg,P,K,field,fin,ch,r,e⟩

/-- The finite coefficient definition is equivalent to a rigid model over
some valuation subring `V ⊆ k` of residue characteristic `p`. -/
theorem canSpecialize_iff_valuation (P : N.RigidForm k) (hp : p.Prime) :
    P.CanSpecialize p ↔ ∃ (V : ValuationSubring k) (_ : CharP (ResidueField V) p)
      (Q : N.RigidForm V), Q.map V.subtype = P := by
  constructor
  · rintro ⟨T,_,Q,L,_,_,_,f,rfl⟩
    obtain ⟨V,hV,ch⟩ := exists_valuation_of_nonunit T.toSubring hp
      (nonunit_of_residue_map (p := p) f)
    exact ⟨V,ch,Q.map (Subring.inclusion hV),rfl⟩
  · rintro ⟨V,ch,Q,rfl⟩
    exact canSpecialize_of_subring V.toSubring Q (residue V) hp

end FusionMultiplicity.Rules.RigidForm

open CategoryTheory

/-- At the category level the gauge and the valuation can be chosen together.
The model gives the original tensor category up to linear tensor equivalence. -/
theorem hasRecouplingReduction_iff_valuation (C : Type*) [Category.{0} C] [FusionCategory k C]
    (hp : p.Prime) :
    HasRecouplingReduction k C p ↔ ∃ (P : RecouplingPresentation k C)
      (V : ValuationSubring k) (_ : CharP (ResidueField V) p) (Q : P.rules.RigidForm V),
      Q.map V.subtype = P.form :=
  exists_congr fun P => P.form.canSpecialize_iff_valuation hp

/-- A single valuation-ring model has a generic fiber and a geometric special
fiber with identical fusion tables for every numbering of the simple labels. -/
theorem HasRecouplingReduction.valuation_fiber {C : Type*} [Category.{0} C] [FusionCategory k C]
    (h : HasRecouplingReduction k C p) (hp : p.Prime) :
    ∃ (P : RecouplingPresentation k C) (V : ValuationSubring k)
      (_ : CharP (ResidueField V) p) (Q : P.rules.RigidForm V),
      let g := (algebraMap (ResidueField V) (AlgebraicClosure (ResidueField V))).comp (residue V)
      Q.map V.subtype = P.form ∧
      Nonempty (FusionCategory (AlgebraicClosure (ResidueField V)) (Q.map g).Space) ∧
      ∀ {n : ℕ} (e : Fin n ≃ P.I), categoryTable k (P.form.data.numbering e) =
        categoryTable (AlgebraicClosure (ResidueField V)) ((Q.map g).data.numbering e) := by
  obtain ⟨P,V,ch,Q,eq⟩ := (hasRecouplingReduction_iff_valuation C hp).mp h
  let g := (algebraMap (ResidueField V) (AlgebraicClosure (ResidueField V))).comp (residue V)
  refine ⟨P,V,ch,Q,eq,⟨(Q.map g).fusion⟩,?_⟩
  intro n e
  rw [← eq]
  exact Q.fiber_table _ g e

end CatLib
