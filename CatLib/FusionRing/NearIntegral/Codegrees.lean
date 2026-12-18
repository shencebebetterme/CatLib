/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:30:23 +08:00
-/
module

public import CatLib.FusionRing.NearIntegral.Representations

/-! # The formal codegree list for a near-integral ring -/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData.IsNearIntegralAt
open Finset Module
open scoped Classical
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {I A : Type*} [Fintype I] [Ring A] {B : BasedRingData I A} {ρ : I}
    (h : B.IsNearIntegralAt ρ) (hu : B.IsUnital)
local notation "b" => B.basis

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable [FiniteDimensional ℂ V]

/-- Formal codegree calculated on the complementary basis. -/
def restricted (f : h.complement hu →+* End ℂ V) : ℂ :=
  (∑ i ∈ univ.erase ρ, LinearMap.trace ℂ V (f (h.project hu (b (B.dual i)))) *
    LinearMap.trace ℂ V (f (h.project hu (b i)))) / (finrank ℂ V : ℂ)

omit [FiniteDimensional ℂ V] in
theorem restrict_value (g : A →+* End ℂ V) (z : g (b ρ) = 0) :
    Codegree.formal B g = h.restricted hu (g.comp (h.complement hu).subtype) := by
  rw [Codegree.formal,← sum_erase_add _ _ (mem_univ ρ),z,map_zero,mul_zero,add_zero,restricted]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have ne := (mem_erase.mp hi).1
  simp only [RingHom.comp_apply,Subring.subtype_apply,h.project_basis hu ne,
    h.project_basis hu (h.dual_ne ne)]

theorem line_value (g : A →+* End ℂ V) (χ : A →+* ℂ)
    (dim : finrank ℂ V = 1) (sc : ∀ x, g x = χ x • 1) :
    Codegree.formal B g = ∑ i, χ (b (B.dual i)) * χ (b i) := by
  simp only [Codegree.formal,sc,map_smul,LinearMap.trace_one,dim,Nat.cast_one,smul_eq_mul,
    mul_one,div_one]

include h hu in
theorem exceptional_value (χ : A →+* ℂ) (nz : χ (b ρ) ≠ 0) :
    (∑ i, χ (b (B.dual i)) * χ (b i)) = (B.nearMass ρ : ℂ) + χ (b ρ) ^ 2 := by
  rw [← sum_erase_add _ _ (mem_univ ρ),h.selfDual,sq,nearMass,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have ne := (mem_erase.mp hi).1
  rw [h.character_basis hu χ nz ne,h.character_basis hu χ nz (h.dual_ne ne),
    Complex.ofReal_pow,sq]
  exact congrArg (fun t : ℝ => (t : ℂ) * (B.fpDim (b i) : ℂ)) (B.fpDim_dual i)

/-- Occurrence as a numerical codegree of an irreducible complex representation. -/
def Occurs (B : BasedRingData I A) (t : ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (g : A →+* End ℂ V), Irreducible g ∧ Codegree.formal B g = t

theorem occurs_line (χ : A →+* ℂ) :
    Occurs B (∑ i, χ (b (B.dual i)) * χ (b i)) := by
  let g := (algebraMap ℂ (End ℂ ℂ)).comp χ
  refine ⟨ℂ,inferInstance,inferInstance,inferInstance,g,
    ⟨inferInstance,fun U _ => IsSimpleOrder.eq_bot_or_eq_top U⟩,?_⟩
  exact line_value g χ (finrank_self ℂ) fun x => Algebra.algebraMap_eq_smul_one (χ x)

/-- Delete the Perron *representation*, retaining its numerical
codegree if another irreducible has the same value. -/
def Inherited (h : B.IsNearIntegralAt ρ) (hu : B.IsUnital) (t : ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (f : h.complement hu →+* End ℂ V), Irreducible f ∧ h.NonPerron hu f ∧ h.restricted hu f = t

theorem codegrees (t : ℂ) :
    Occurs B t ↔ h.Inherited hu t ∨
      t = (B.nearMass ρ : ℂ) + (B.fpDim (b ρ) : ℂ) ^ 2 ∨
      t = (B.nearMass ρ : ℂ) + h.negativeCharacter hu (b ρ) ^ 2 := by
  let p := Complex.ofRealHom.comp (B.fpDimRingHom hu (B.isTransitive_of_unital hu))
  constructor
  · rintro ⟨W,ag,m,fd,g,irr,rfl⟩
    let := irr.1
    by_cases z : g (b ρ) = 0
    · exact Or.inl ⟨W,ag,m,fd,_,h.restrict_irreducible hu g irr z,h.restrict_nonPerron hu g z,
        (h.restrict_value hu g z).symm⟩
    obtain ⟨d,χ,e,sc⟩ := h.nonzero_classification hu g irr z
    rw [line_value g χ d sc,h.exceptional_value hu χ ((h.character_ne_zero_iff hu χ).mpr e)]
    rcases e with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨W,ag,m,fd,f,irr,np,rfl⟩ | rfl | rfl)
    · obtain ⟨g,⟨j,r,z⟩,_⟩ := h.extension hu f irr np
      have eq : g.comp (h.complement hu).subtype = f := RingHom.ext r
      exact ⟨W,ag,m,fd,g,j,by rw [h.restrict_value hu g z,eq]⟩
    · exact (h.exceptional_value hu p ((h.character_ne_zero_iff hu p).mpr (.inl rfl))) ▸
        (occurs_line (B := B) p)
    · rw [← h.exceptional_value hu _ ((h.character_ne_zero_iff hu _).mpr (.inr rfl))]
      exact occurs_line _

end CatLib.BasedRingData.IsNearIntegralAt
