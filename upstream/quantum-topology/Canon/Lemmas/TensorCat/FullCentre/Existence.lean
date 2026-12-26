/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Indecomposable finite semisimple module categories have a Lagrangian full centre.
-/
public import Canon.Lemmas.TensorCat.CentralAlgebra.Algebra
public import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
public import Canon.Lemmas.TensorCat.CentralizerFunctor
public import Canon.Lemmas.TensorCat.Dual.SeparableMop
public import Canon.Lemmas.TensorCat.FPdimCatEquivalence
public import Canon.Lemmas.TensorCat.FPdimCatLowerBound
public import Canon.Lemmas.TensorCat.GroupTheoretical.CentralAlgebra
public import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
public import Canon.Lemmas.TensorCat.MoritaCentre.EquivalenceCriterion
public import Canon.Lemmas.TensorCat.SemisimpleExact
public import Canon.Lemmas.TensorCat.UnitComponentFamily
public import Canon.TensorCat.Condensable
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

@[expose] public section
/-! # The full centre of an indecomposable module category is a Lagrangian algebra -/

universe w v u v₃ u₃ v' u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
open MonoidalOpposite

noncomputable section

namespace TensorCat.FullCentre

open DrinfeldCenter (forget)

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [IsFiniteAbelian k M] [IsSemisimple M]

variable [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

variable {k C M}

omit [∀ X : C, PreservesFiniteColimits (actionLeft M X)] in
/-- An algebra isomorphic to a separable one is separable. -/
theorem isSeparableAlgebra_of_iso {V : Type u'} [Category.{v'} V] [MonoidalCategory V] {A B : V}
    [MonObj A] [MonObj B] (f : A ≅ B) [IsMonHom f.hom] (hA : IsSeparableAlgebra A) :
    IsSeparableAlgebra B := by
  obtain ⟨s, h1, h2, h3⟩ := hA
  have hμ : μ[B] = (f.inv ⊗ₘ f.inv) ≫ μ[A] ≫ f.hom := by
    rw [IsMonHom.mul_hom f.hom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id]
    simp
  refine ⟨f.inv ≫ s ≫ (f.hom ⊗ₘ f.hom), ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← IsMonHom.mul_hom f.hom, reassoc_of% h1, Iso.inv_hom_id]
  · have hs : B ◁ (f.inv ≫ s ≫ (f.hom ⊗ₘ f.hom)) =
        (f.inv ⊗ₘ f.inv) ≫ A ◁ s ≫ (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id]
    have hr : ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) ≫ μ[B] ▷ B = μ[A] ▷ A ≫ (f.hom ⊗ₘ f.hom) := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
        IsMonHom.mul_hom f.hom]
    rw [hs]
    simp only [Category.assoc]
    rw [associator_inv_naturality_assoc, hr, reassoc_of% h2, hμ]
    simp
  · have hs : (f.inv ≫ s ≫ (f.hom ⊗ₘ f.hom)) ▷ B =
        (f.inv ⊗ₘ f.inv) ≫ s ▷ A ≫ ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id]
    have hr : (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ B ◁ μ[B] = A ◁ μ[A] ≫ (f.hom ⊗ₘ f.hom) := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
        IsMonHom.mul_hom f.hom]
    rw [hs]
    simp only [Category.assoc]
    rw [associator_naturality_assoc, hr, reassoc_of% h3, hμ]
    simp

end TensorCat.FullCentre
