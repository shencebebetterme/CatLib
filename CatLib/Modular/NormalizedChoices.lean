/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:30:36 +08:00
-/
module

public import CatLib.Modular.NormalizedSymmetry

/-! # Independence of the bidual comparison for normalized Hopf links -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory MonoidalCategory CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Two isomorphisms from a simple differ by a nonzero scalar. -/
theorem exists_scaleIso {X T : C} [Simple X] (p q : X ≅ T) :
    ∃ a : kˣ, q = scaleIsoByUnit a p := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (q.hom ≫ p.inv)
  have ht : c • p.hom = q.hom := by simpa [Linear.smul_comp] using hc =≫ p.hom
  have hn : c ≠ 0 := by
    intro h
    apply id_nonzero X
    rw [← q.hom_inv_id, ← ht, h, zero_smul, Limits.zero_comp]
  exact ⟨Units.mk0 c hn, Iso.ext ht.symm⟩

variable [BraidedCategory C] (ψ : 𝟭 C ≅ doubleDual C)

/-- The trace of the link normalized by the positive dimensions can use
independent bidual comparisons on the two colors. -/
theorem tensorComparison_link_trace_of_iso (X Y : C) [Simple X] [Simple Y]
    (x : X ≅ (doubleDual C).obj X) (y : Y ≅ (doubleDual C).obj Y) :
    quantumDimension k ((doubleBraiding X Y).hom ≫ ((x ⊗ᵢ y) ≪≫ doubleDualTensor X Y).hom) =
      quantumDimension k x.hom * quantumDimension k y.hom * normalizedS k ψ X Y := by
  obtain ⟨a,rfl⟩ := exists_scaleIso k (X := X) (ψ.app X) x
  obtain ⟨b,rfl⟩ := exists_scaleIso k (X := Y) (ψ.app Y) y
  have scaled {U V : C} (n : k) (f : U ⟶ V) {W : C} (g : V ⟶ (doubleDual C).obj W) (e : W ⟶ U) :
      quantumDimension k (e ≫ (n • f) ≫ g) = n * quantumDimension k (e ≫ f ≫ g) := by
    rw [Linear.smul_comp, Linear.comp_smul, ← quantumDimensionLinear_apply, map_smul]
    rfl
  change quantumDimension k (_ ≫ (((a : k) • (ψ.app X).hom) ⊗ₘ ((b : k) • (ψ.app Y).hom)) ≫ _) =
    quantumDimensionLinear k X ((a : k) • (ψ.app X).hom) *
      quantumDimensionLinear k Y ((b : k) • (ψ.app Y).hom) * _
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, ← tensorHom_def, scaled,
    map_smul, map_smul]
  have h := tensorComparison_link_trace k ψ X Y
  change quantumDimension k (_ ≫ (_ ⊗ₘ _) ≫ _) = _ at h
  rw [h]
  change _ = ((a : k) * rightDim k ψ X) * ((b : k) * rightDim k ψ Y) * _
  ring

/-- EGNO 8.19.1. The normalized entry on two simple objects is
independent of the natural comparison with the double dual. -/
theorem normalizedS_choice (φ : 𝟭 C ≅ doubleDual C) (X Y : C) [Simple X] [Simple Y] :
    normalizedS k ψ X Y = normalizedS k φ X Y := by
  have h := tensorComparison_link_trace_of_iso k ψ X Y (φ.app X) (φ.app Y)
  rw [tensorComparison_link_trace k φ X Y] at h
  exact mul_left_cancel₀ (mul_ne_zero (rightDim_ne_zero k φ X) (rightDim_ne_zero k φ Y)) h.symm

/-- Relabeling either simple by an isomorphic object preserves the normalized entry. -/
theorem normalizedS_congr {X X' Y Y' : C} [Simple X] [Simple X'] [Simple Y] [Simple Y']
    (i : X ≅ X') (j : Y ≅ Y') :
    normalizedS k ψ X Y = normalizedS k ψ X' Y' := by
  have right (A : C) [Simple A] {B B' : C} [Simple B] [Simple B'] (e : B ≅ B') :
      normalizedS k ψ A B = normalizedS k ψ A B' := by
    have natural := (negativeLoop k ψ A).naturality e.hom
    rw [negativeLoop_simple, negativeLoop_simple] at natural
    change e.hom ≫ ((leftDim k ψ A * normalizedS k ψ A B') • 𝟙 B') =
      ((leftDim k ψ A * normalizedS k ψ A B) • 𝟙 B) ≫ e.hom at natural
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at natural
    have nz : e.hom ≠ 0 := fun h => id_nonzero B (by rw [← e.hom_inv_id, h, Limits.zero_comp])
    exact mul_left_cancel₀ (leftDim_ne_zero k ψ A) (smul_left_injective k nz natural.symm)
  rw [right X j, normalizedS_comm k ψ X Y', right Y' i, normalizedS_comm k ψ Y' X']

end CatLib.BraidedFusionTrace
