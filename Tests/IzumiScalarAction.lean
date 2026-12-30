/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:12:17 +08:00
-/
module

import CatLib.Classification.RankFive.Izumi.ComplexConjugate

/-! # Scalar action, complex-conjugate pairs and compatibility with reduction -/

open CategoryTheory CatLib CatLib.FusionTable CatLib.FusionMultiplicity CatLib.TensorCategory
open CatLib.IzumiXu

universe u v u' v'
local notation "L" => RankFive.table_laws RankFive.Model.izumiEquivariantization

section
variable (s : Branch) (P : Realization.{u,v} ℂ (row s).table_laws)
    (Q : Realization.{u',v'} ℂ (row s).table_laws)

example : ∃! b, IsTensorEquivalent ℂ (P.conjugate (Galois.automorphism s b)).C Q.C :=
  Classification.unique_scalar s P Q

example : TensorCategory.globalDim ℂ P.C = TensorCategory.globalDim ℂ Q.C ↔
    ∃! a, IsTensorEquivalent ℂ (P.conjugate (Hilbert.conjugation a)).C Q.C :=
  Classification.same_dimension_iff s P Q

example : ¬ IsTensorEquivalent ℂ (P.conjugate starRingAut).C P.C :=
  Classification.no_real_class s P

example : Nat.card (Set.range (Realization.scalarAction.{1,0} ℂ (row s).table_laws)) = 4 :=
  Classification.scalar_image_card s

example (x : Quotient (Galois.tensorRel s)) :
    Classification.tensorClasses s (Realization.onTensor starRingAut x) =
      (!(Classification.tensorClasses s x).1,(Classification.tensorClasses s x).2) := by
  rw [Classification.tensorClasses_onTensor]
  have h : Galois.coordinate s starRingAut = (true,false) := Galois.coordinate_conjugation s true
  rw [h,Galois.translate_apply]
  simp

end

section
variable (P : Realization.{u,v} ℂ L) (Q : Realization.{u',v'} ℂ L)

example : ∃! b, IsTensorEquivalent ℂ (P.conjugate (Galois.automorphism .six b)).C Q.C :=
  RankFive.Izumi.unique_scalar P Q

example (p : IsPseudoUnitary P.C) (q : IsPseudoUnitary Q.C) :
    ∃! a, IsTensorEquivalent ℂ (P.conjugate (Hilbert.conjugation a)).C Q.C :=
  (RankFive.Izumi.same_sign_iff P Q).mp (iff_of_true p q)

example (x : Quotient RankFive.Izumi.tensorRel.{u,v}) (σ : ℂ ≃+* ℂ) :
    RankFive.Izumi.reductionEquiv (Realization.onTensor σ x) =
      Realization.onTensor σ (RankFive.Izumi.reductionEquiv x) :=
  RankFive.Izumi.reductionEquiv_onTensor σ x

example : Nat.card (Set.range (Realization.scalarAction.{u,v} ℂ L)) = 4 :=
  RankFive.Izumi.scalar_image_card

end

#print axioms CatLib.FusionTable.Realization.scalarAction
#print axioms CatLib.FusionTable.Realization.globalDim_star
#print axioms CatLib.FusionTable.Realization.pseudoUnitary_star_iff
#print axioms CatLib.IzumiXu.Galois.scalar_criterion
#print axioms CatLib.IzumiXu.Classification.scalar_comparison
#print axioms CatLib.IzumiXu.Classification.unique_scalar
#print axioms CatLib.IzumiXu.Classification.scalar_image_card
#print axioms CatLib.IzumiXu.Classification.no_real_class
#print axioms CatLib.IzumiXu.Classification.same_dimension_iff
#print axioms CatLib.RankFive.Izumi.reductionEquiv_onTensor
#print axioms CatLib.RankFive.Izumi.unique_scalar
#print axioms CatLib.RankFive.Izumi.scalar_image_card
#print axioms CatLib.RankFive.Izumi.no_real_class
#print axioms CatLib.RankFive.Izumi.same_sign_iff
#print axioms CatLib.RankFive.Izumi.same_dimension_iff
