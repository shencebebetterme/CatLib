/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:41:30 +08:00
-/
module

import CatLib.FusionCategory.Grothendieck.ScalarAction
import CatLib.FusionCategory.Unitarity.Galois

/-! # Scalar twists and unitarizability in arbitrary rank -/

noncomputable section
open CatLib CatLib.TensorCategory CatLib.GradedHilbert CatLib.FusionCenter CategoryTheory
open scoped IntermediateField
universe u v w
set_option backward.isDefEq.respectTransparency false

example {k : Type w} [Field k] (P : FusionModel.{u,v,w} k)
    (Q : FusionModel k) (σ : k ≃+* k) :
    IsTensorEquivalent k (P.conjugate σ).carrier (Q.conjugate σ).carrier ↔
      IsTensorEquivalent k P.carrier Q.carrier :=
  P.conjugate_tensor_iff Q σ

example {k : Type w} [Field k] (P : FusionModel.{u,v,w} k) (σ τ : RingAut k) :
    FusionModel.scalarAction k (τ * σ) (Quotient.mk (FusionModel.tensorSetoid k) P) =
      Quotient.mk (FusionModel.tensorSetoid k) ((P.conjugate σ).conjugate τ) := by
  rw [map_mul]
  rfl

example {k : Type w} [Field k] [IsAlgClosed k] (σ : RingAut k)
    (x : Quotient (FusionModel.tensorSetoid.{u,v,w} k))
    (h : FusionModel.scalarAction k σ x = x) :
    σ (FusionModel.classDimension x) = FusionModel.classDimension x := by
  rw [← FusionModel.classDimension_scalarAction, h]

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

example (e : IsTensorEquivalent ℂ C D) (σ : ℂ ≃ₐ[ℚ] ℂ) (h : HasUnitaryConjugate C) :
    letI := FusionCategory.conjugate (C := D) σ.toRingEquiv
    HasUnitaryConjugate D :=
  (HasUnitaryConjugate.conjugate_iff (C := D) σ).mpr (e.hasUnitaryConjugate_iff.mp h)

example (h : HasUnitaryConjugate C) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (globalDim ℂ C) = (fusionGlobalFPDim (C := C) ℂ : ℂ) :=
  hasPseudoUnitaryConjugate_iff.mp h.pseudoUnitary

example (h : HasUnitaryConjugate C) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ (X : C) [Simple X] (e : X ≅ (doubleDual C).obj X),
      σ (squaredNormOfIso ℂ e) = (fusionFPDim ℂ X : ℂ) ^ 2 := by
  obtain ⟨σ,p⟩ := h.pseudoUnitary
  exact ⟨σ,(pseudoUnitary_conjugate_iff_squaredNorm (C := C) σ).mp p⟩

example (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (h : minpoly ℤ (globalDim ℂ C) = minpoly ℤ (fusionGlobalFPDim (C := C) ℂ : ℂ)) :
    IntermediateField.adjoin ℚ (Set.range (fun i => squaredNormOfIso ℂ (s i))) =
      ℚ⟮globalDim ℂ C⟯ :=
  (hasPseudoUnitaryConjugate_iff_minpoly.mpr h).adjoin_squaredNorm s

example (F : C ⥤ D) [F.Additive] [F.Monoidal] [F.Linear ℂ] [F.Full]
    (h : HasUnitaryConjugate D) :
    HasUnitaryConjugate C ∧ ℚ⟮globalDim ℂ C⟯ ≤ ℚ⟮globalDim ℂ D⟯ :=
  ⟨h.of_full F, h.pseudoUnitary.globalDimField_le F⟩

example (F : C ⥤ D) [F.Additive] [F.Monoidal] [F.Linear ℂ] [F.Full]
    (p : IsPseudoUnitary D) : IsPseudoUnitary C :=
  p.of_full F

example (σ : ℂ ≃+* ℂ) (h : Continuous σ) :
    (letI := FusionCategory.conjugate (C := C) σ
     Nonempty (UnitaryModel C)) ↔ Nonempty (UnitaryModel C) :=
  unitaryModel_conjugate_iff_of_continuous σ h

#print axioms FusionModel.scalarAction
#print axioms FusionModel.classDimension_scalarAction
#print axioms FusionTable.Realization.forgetTable_scalarAction
#print axioms FusionModel.simultaneous_pseudoUnitary_iff_sum
#print axioms FusionModel.simultaneous_pseudoUnitary_iff_minpoly
#print axioms hasPseudoUnitaryConjugate_iff_minpoly
#print axioms HasPseudoUnitaryConjugate.adjoin_squaredNorm
#print axioms IsPseudoUnitary.of_full
#print axioms HasUnitaryConjugate.of_full
#print axioms HasPseudoUnitaryConjugate.of_full
#print axioms HasPseudoUnitaryConjugate.globalDimField_le
#print axioms HasUnitaryConjugate.conjugate_iff
#print axioms HasPseudoUnitaryConjugate.conjugate_iff
#print axioms TensorCategory.IsTensorEquivalent.hasUnitaryConjugate_iff
#print axioms unitaryModel_conjugate_iff_of_continuous
