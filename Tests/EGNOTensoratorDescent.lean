/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:13:24 +08:00
-/
import CatLib.FusionCategory.Finiteness.TensoratorDescent

open CategoryTheory CatLib CatLib.DavydovYetter
noncomputable section

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D ι κ : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [Fintype ι]

example (m : F.Monoidal) (b : Module.Basis ι k (TwoCochain F))
    (c : Module.Basis κ k (ThreeCochain F))
    (h : ∀ a i j, c.coord a (associativityForm F k (b i) (b j)) ∈ algebraicClosure ℚ k) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ n : F.Monoidal,
      (∃ e : F ≅ F, Compatible (tensorator F m) (tensorator F n) e) ∧
      ∀ i, b.coord i (tensorator F n) ∈ K :=
  exists_numberField_tensorator k F m b (Affine.algebraicCoefficients_of_basis _ b c h)

#print axioms Affine.exists_numberField_of_tangent
#print axioms Affine.Family.exists_polynomial
#print axioms Affine.algebraicCoefficients_of_basis
#print axioms Affine.AlgebraicCoefficients.specialize
#print axioms Affine.Parameters.exists_numberField_quadratic
#print axioms exists_numberField_tensorator
