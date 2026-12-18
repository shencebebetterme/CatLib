/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:34:45 +08:00
-/
module

public import CatLib.FusionRing.CharacterCompleteness
public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.RingTheory.Localization.Module

/-! # When all characters of a finite free ring are conjugate -/

@[expose] public section
noncomputable section
namespace CatLib.CharacterOrbit
open IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {A I : Type*} [Ring A] [Fintype I] (B : Module.Basis I ℤ A)
    (χ : A →+* ℂ)

def fieldOfValues : IntermediateField ℚ ℂ :=
  adjoin ℚ (Set.range fun i => χ (B i))

theorem finite : FiniteDimensional ℚ (fieldOfValues B χ) := by
  let := Module.Finite.of_basis B
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨i,rfl⟩
  exact ((IsIntegral.of_finite ℤ (B i)).map χ.toIntAlgHom).tower_top

theorem orbit :
    let K := fieldOfValues B χ
    ∃ σ : (K →ₐ[ℚ] ℂ) → (ℂ ≃ₐ[ℚ] ℂ),
      Function.Injective (fun i => (σ i).toRingHom.comp χ) := by
  let K := fieldOfValues B χ
  let := finite B χ
  choose σ ext using extend_complex_embedding K
  refine ⟨σ,fun i j h => ?_⟩
  apply adjoin_algHom_ext ℚ
  rintro _ ⟨a,rfl⟩
  let x : K := ⟨χ (B a),subset_adjoin ℚ _ (Set.mem_range_self a)⟩
  change i x = j x
  rw [← ext i x,← ext j x]
  exact DFunLike.congr_fun h (B a)

theorem rank_le (indep : LinearIndependent ℤ fun i => χ (B i)) :
    Fintype.card I ≤ Module.finrank ℚ (fieldOfValues B χ) := by
  let K := fieldOfValues B χ
  let := finite B χ
  let u (i : I) : K := ⟨χ (B i),subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  have lin : LinearIndependent ℚ u := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    exact LinearIndependent.of_comp (K.val.toLinearMap.restrictScalars ℤ) indep
  exact lin.fintype_card_le_finrank

theorem full (indep : LinearIndependent ℤ fun i => χ (B i)) :
    Module.finrank ℚ (fieldOfValues B χ) = Fintype.card I ∧
    ∀ ψ : A →+* ℂ, ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ.toRingHom.comp χ = ψ := by
  let K := fieldOfValues B χ
  let := finite B χ
  obtain ⟨σ,hσ⟩ := orbit B χ
  have e : Fintype.card (K →ₐ[ℚ] ℂ) = Fintype.card I :=
    le_antisymm (card_le_of_distinct_characters B _ hσ)
      (by rw [AlgHom.card]; exact rank_le B χ indep)
  refine ⟨(AlgHom.card ℚ K ℂ).symm.trans e,fun ψ => ?_⟩
  obtain ⟨i,rfl⟩ := characters_exhaustive B _ hσ e ψ
  exact ⟨σ i,rfl⟩

/-- A full orbit of characters separates the integral basis. -/
theorem independent (ψ : I → A →+* ℂ) (inj : Function.Injective ψ)
    (move : ∀ j, ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i, σ (χ (B i)) = ψ j (B i)) :
    LinearIndependent ℤ fun i => χ (B i) := by
  let b := basisOfLinearIndependentOfCardEqFinrank' _
    (characterRows_linearIndependent B ψ inj) (by simp)
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  let l : (I → ℂ) →ₗ[ℂ] ℂ :=
    ∑ i, (c i:ℂ) • LinearMap.proj i
  have apply (v : I → ℂ) : l v = ∑ i, c i * v i := by
    simp [l,LinearMap.sum_apply]
  have z : l = 0 := by
    apply b.ext
    intro j
    obtain ⟨σ,hσ⟩ := move j
    have e := congrArg σ h
    simp only [map_sum,zsmul_eq_mul,map_mul,map_intCast,hσ,map_zero] at e
    simpa only [apply,b,coe_basisOfLinearIndependentOfCardEqFinrank',LinearMap.zero_apply] using e
  intro i
  have q := apply (Pi.single i 1)
  simp [z,Pi.single_apply] at q
  exact_mod_cast q.symm

end CatLib.CharacterOrbit
