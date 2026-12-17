/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:49:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterField
public import CatLib.FusionCategory.Frobenius.IntegralDescent
public import CatLib.NumberTheory.BoundedPowerSums

/-! # An integral character criterion over the complex numbers

For a semisimple complex representation of a finitely generated group,
integrality of the character gives a stable spanning group. The trace
pairing embeds the integral operator span in a finite sum of copies
of the ring of integers of the translated character field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open NumberField Module External
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)
local notation "tr" => LinearMap.trace ℂ V

def IntegralCharacter : Prop := ∀ g, IsIntegral ℤ (tr (ρ g))

theorem StableSpan.character {ρ : Representation ℂ G V} (h : StableSpan ρ) :
    IntegralCharacter ρ := by
  intro g
  simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues (ρ g)
    (fun _ => h.integral g) 1

variable [Group.FG G]

theorem fg_complex_operators [ρ.IsSemisimpleRepresentation] (h : IntegralCharacter ρ) :
    (Submodule.span ℤ (Set.range ρ)).FG := by
  obtain ⟨ι,s,_,span,li⟩ := exists_linearIndependent' ℂ ρ
  let := li.finite
  let := Fintype.ofFinite ι
  obtain ⟨K,nf,mem⟩ := translated_character_field ρ s span li h
  let j : 𝓞 K →ₗ[ℤ] ℂ := (Algebra.linearMap K ℂ).restrictScalars ℤ ∘ₗ
    (Algebra.linearMap (𝓞 K) K).restrictScalars ℤ
  have : Module.Finite ℤ j.range := Module.Finite.iff_fg.mpr (Submodule.fg_range j)
  let N := Submodule.span ℤ (Set.range ρ)
  let f (i : ι) := (tr).comp (LinearMap.mul ℂ (End ℂ V) (ρ (s i)))
  have entry (i : ι) : N ≤ j.range.comap ((f i).restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    let x : K := ⟨tr (ρ (s i) * ρ g),mem i g⟩
    have hx : IsIntegral ℤ x := by
      apply (isIntegral_algebraMap_iff (A := K) (B := ℂ)).mp
      change IsIntegral ℤ (tr (ρ (s i) * ρ g))
      rw [← map_mul]
      exact h _
    exact ⟨⟨x,hx⟩,rfl⟩
  let F : N →ₗ[ℤ] (ι → j.range) := LinearMap.pi fun i =>
    (((f i).restrictScalars ℤ).comp N.subtype).codRestrict _ (fun x => entry i x.property)
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_injective F
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X hx
  apply Subtype.ext
  apply trace_basis_separates ρ s span (Submodule.span_le_restrictScalars ℤ ℂ _ X.property)
  exact fun i => congrArg Subtype.val (congrFun hx i)

theorem stableSpan_iff_character [ρ.IsSemisimpleRepresentation] :
    StableSpan ρ ↔ IntegralCharacter ρ :=
  ⟨StableSpan.character,fun h => exists_invariant_span_of_fg_operator_span ρ
    (Module.finBasis ℂ V) (fg_complex_operators ρ h)⟩

theorem integralModel_iff_character (irr : ρ.IsIrreducible) :
    IntegralModel ρ ↔ IntegralCharacter ρ :=
  (integralModel_iff_stableSpan irr).trans (stableSpan_iff_character ρ)

end CatLib.Frobenius.Constituent
