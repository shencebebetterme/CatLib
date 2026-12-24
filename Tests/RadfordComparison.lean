/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:11:40 +08:00
-/
import papers.P2004_Etingof_Nikshych_Ostrik_RadfordFormula.Main

/-! # The Radford formula and its consequences without algebraic closure -/

open CategoryTheory MonoidalCategory CatLib
noncomputable section
universe u v

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
  {D : C} (hD : IsDistinguishedObject D)

include hD in
example : Function.Bijective (algebraMap k (End D)) := hD.scalars k

example (X : C) :
    (doubleDual C).obj X ≅ ((Dᘁ : C) ⊗ (doubleLeftDual C).obj X) ⊗ D :=
  (Radford.isomorphism k hD).app X

include hD in
example [BraidedCategory C] (X : C) : Centralizes D X :=
  Radford.distinguished_centralizes k hD X

include hD in
example {n : ℕ} (e : tensorPowerObject D n ≅ 𝟙_ C) :
    Radford.doubleDualOrder k C ∣ 2 * n :=
  Radford.doubleDualOrder_dvd_twice k C hD e

example [BraidedCategory C] {P : Type*} [Category* P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{v,max u v} k C C P) (h : FusionCenter.IsFactorizable k C T) :
    IsUnimodularCategory C :=
  FusionCenter.isUnimodular_of_isFactorizable k C T h

#print axioms IsProjectiveCover.scalar_top_socle_of_split
#print axioms IsProjectiveCover.top_split
#print axioms IsDistinguishedObject.scalars
#print axioms IsDistinguishedObject.coevaluation_iso_of_projective_ranks
#print axioms IsDistinguishedObject.finrank_end
#print axioms IsDistinguishedObject.finrank_hom
#print axioms IsDistinguishedObject.isTensorInvertible
#print axioms IsDistinguishedObject.doubleDual_simple_iso
#print axioms Radford.pairing
#print axioms Radford.distinguished_centralizes
#print axioms Radford.isomorphism_drinfeld
#print axioms Radford.exists_period
#print axioms Radford.doubleDualOrder_dvd_twice
#print axioms FusionCenter.isUnimodular_of_isFactorizable
#print axioms FusionCenter.simple_iso_unit_of_factorizable
