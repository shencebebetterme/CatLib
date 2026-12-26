/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:36:18 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Factors
public import CatLib.FusionCategory.Dimension.Factorization
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence

/-! # The dimension-five product contains both spherical Fibonacci forms -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
open RankFour
set_option backward.isDefEq.respectTransparency false

open FusionCenter
attribute [local instance] ClosedSimpleClasses.fusionCategory

local notation "s₅" => (Real.sqrt 5 : ℂ)
local notation "d₊" => ((5 + s₅) / 2)
local notation "d₋" => ((5 - s₅) / 2)

variable {C D : Type*} [CategoryTheory.Category.{0} C] [FusionCategory ℂ C]
    [CategoryTheory.Category.{0} D] [FusionCategory ℂ D]

def mass (p : PivotalStructure C) := categoricalDimOfIso ℂ (fun i => p.iso.app i.rep)

theorem mass_equiv {p : PivotalStructure C} {q : PivotalStructure D}
    (h : PivotallyEquivalent ℂ p q) : mass p = mass q := by
  obtain ⟨e,lin,m,_⟩ := h
  exact categoricalDimOfIso_equivalence ℂ _ _ e

theorem mass_conjugate {p : PivotalStructure C} {q : PivotalStructure D}
    {σ : ℂ ≃ₐ[ℚ] ℂ} (h : Split.ConjugatePivot p q σ) : mass p = σ (mass q) := by
  have w := conjugate_categoricalDim (C := D) σ.toRingEquiv (fun i => q.iso.app i.rep)
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  exact (mass_equiv h).trans w

theorem mass_standard : mass pivot = d₊ := by
  obtain ⟨s,h⟩ := pseudoUnitary
  unfold mass
  rw [categoricalDimOfIso_independent ℂ _ s,h,global_dimension,tau_fp,Real.goldenRatio]
  push_cast
  ring

def IsConjugate (p : PivotalStructure C) : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ s₅ = -s₅ ∧ Split.ConjugatePivot p pivot σ

theorem mass_other {p : PivotalStructure C} (h : IsConjugate p) : mass p = d₋ := by
  obtain ⟨σ,hσ,t⟩ := h
  rw [mass_conjugate t,mass_standard,map_div₀,map_add,hσ,map_ofNat,map_ofNat,sub_eq_add_neg]

theorem opposite_forms {p : PivotalStructure C} {q : PivotalStructure D}
    (hp : IsForm p) (hq : IsForm q) (dim : mass p * mass q = 5) :
    (PivotallyEquivalent ℂ p pivot ∧ IsConjugate q) ∨
      (PivotallyEquivalent ℂ q pivot ∧ IsConjugate p) := by
  have sq : s₅^2 = 5 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rcases hp with a|a <;> rcases hq with b|b
  · rw [mass_equiv a,mass_equiv b,mass_standard] at dim
    have e : s₅ = -1 := by linear_combination 2/5*dim - sq/10
    rw [e] at sq
    norm_num at sq
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨b,a⟩
  · rw [mass_other a,mass_other b] at dim
    have e : s₅ = 1 := by linear_combination -2/5*dim + sq/10
    rw [e] at sq
    norm_num at sq

variable [Fintype (SimpleClass C)]

theorem mixed_factors (p : PivotalStructure C) (dim : mass p = 5)
    (h : Model.fibonacciSquared.Represents C) :
    ∃ S T : ClosedSimpleClasses ℂ C, S.ExactFactorization T ∧
      PivotallyEquivalent ℂ (p.restrict S.property.ι) pivot ∧
      IsConjugate (p.restrict T.property.ι) := by
  obtain ⟨P⟩ := SquareFactors.of_model h
  have w : mass (p.restrict P.first.property.ι) * mass (p.restrict P.second.property.ι) = 5 :=
    (P.exact_pair.categoricalDim_mul p _ _ _).symm.trans dim
  rcases opposite_forms (P.factor_form 1 (.inl rfl) p) (P.factor_form 2 (.inr rfl) p) w with a|a
  · exact ⟨_,_,P.exact_pair,a⟩
  · exact ⟨_,_,P.exact_pair.symm,a⟩

end CatLib.Fibonacci
