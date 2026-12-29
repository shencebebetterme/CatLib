/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:10:00 +08:00
-/
module

public import CatLib.Classification.RankFive.Characters
public import CatLib.Classification.RankFive.DimensionField
public import CatLib.Classification.RankFive.SmallCodegree

/-! # The rational row in quartic degree

Ordinary characters in Palcoux, *Grothendieck rings of complex
fusion categories, rank 5*, §§6.3 and 14.1 (pp. 11 and 27).
Neither the existence of the rational row nor self-duality uses
pseudo-unitarity.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector
  Codegree InducedUnit Frobenius.Tower.OrbitDegree Finset
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

variable (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)

include rank irr

theorem card_perron_rows : (rowOrbit d).card = Module.finrank ℚ K := by
  let := finite_rows (C := C)
  let := Fintype.ofFinite (Set.range (fun σ : A => σ.toRingHom.comp d))
  rw [rowOrbit, Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
  exact perron_orbit_card rank irr

variable (deg : Module.finrank ℚ (dimensionField C) = 4)
include deg

theorem quartic_rational :
    ∃ χ : R, (∀ ψ, ψ ∉ rowOrbit d ↔ ψ = χ) ∧ (∀ σ : A, σ.toRingHom.comp χ = χ) ∧
      ∃ f : ℕ, dualCodegree χ = f := by
  let := Fintype.ofEquiv _ (rowEquiv rank)
  have card : (univ \ rowOrbit d).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, row_card rank, card_perron_rows rank irr,
      deg]
  obtain ⟨χ, hχ⟩ := card_eq_one.mp card
  have out (ψ : R) : ψ ∉ rowOrbit d ↔ ψ = χ := by
    have e := congrArg (fun s : Finset R => ψ ∈ s) hχ
    simpa using e
  have fixed (σ : A) : σ.toRingHom.comp χ = χ := by
    apply (out _).mp
    intro h
    apply (out χ).mpr rfl
    have e := rowOrbit_closed d σ.symm _ h
    have id : σ.symm.toRingHom.comp (σ.toRingHom.comp χ) = χ := by
      ext x
      exact σ.symm_apply_apply _
    rwa [id] at e
  exact ⟨χ, out, fixed, codegree_nat_of_integral χ (isIntegralRow_of_fixed χ fixed)⟩

theorem quartic_self_dual (i : SimpleClass C) : fusionDualClass ℂ i = i := by
  let := Fintype.ofEquiv _ (rowEquiv rank)
  refine self_dual_of_full_real (id : R → R) Function.injective_id
    ((row_card rank).trans rank.symm) ?_ i
  obtain ⟨χ, out, fixed, _⟩ := quartic_rational rank irr deg
  intro ψ j
  by_cases mem : ψ ∈ rowOrbit d
  · obtain ⟨σ, rfl⟩ := (mem_rowOrbit _ _).mp mem
    simp only [id, RingHom.comp_apply, fusionFPCharacter_of]
    exact dimensionField_conjugates_real C ⟨_, fp_mem_dimensionField rank irr j⟩ σ
  · rw [(out ψ).mp mem, id, (isIntegralRow_of_fixed χ fixed j).choose_spec, map_intCast]

end CatLib.RankFive
