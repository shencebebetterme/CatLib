/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:21:30 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.NormalForm
public import CatLib.Models.TambaraYamagami.Equivalence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Classification of Tambara–Yamagami fusion systems

Fixing the labels determines a unique pair `(χ, τ)` in each gauge orbit.
Allowing changes of labels identifies exactly the isometric pairs with equal
scalar, by `nonempty_parameterIso_iff_gauge`.
-/

@[expose] public section
namespace CatLib.TambaraYamagami
open Label Recoupling

variable {A k : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [Field k]
  {χ ψ : A → A → kˣ} {τ σ : k}

/-- For valid parameters every admissible entry of the standard associator is
nonzero, including all entries of the Fourier block `τ * χ(x,y)⁻¹`. -/
theorem IsParameterPair.fusionSystem (h : IsParameterPair χ τ) :
    IsFusionSystem (fSymbol χ τ) where
  supported a b c d p q hn := by
    unfold fSymbol at hn
    split at hn
    · assumption
    · contradiction
  row a b c d p hp hd := by
    have pos : 0 < ∑ q, fusion a q d * fusion b c q := by
      rw [← fusion_assoc]
      exact Finset.sum_pos_iff.mpr
        ⟨p, Finset.mem_univ _, Nat.mul_pos (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hd)⟩
    obtain ⟨q, _, hq⟩ := Finset.sum_pos_iff.mp pos
    refine ⟨q, ?_⟩
    unfold fSymbol
    rw [ite_eq_left ⟨hp, hd, right_ne_zero_of_mul hq.ne', left_ne_zero_of_mul hq.ne'⟩]
    split <;> simp [IsParameterPair.tau_ne_zero (χ := χ) (τ := τ)]
  pentagon := (pentagon_iff χ τ (fun a => ⟨IsSymmetricBicharacter.map_zero_left _,
    IsSymmetricBicharacter.map_zero_right _⟩)).mpr h

omit [Fintype A] in
/-- With the labeling fixed, even an arbitrary gauge between standard
associators forces both `χ = ψ` and `τ = σ`. -/
theorem parameters_eq_of_gauge {u : Label A → Label A → Label A → kˣ}
    (e : gaugeTransform u (fSymbol χ τ) = fSymbol ψ σ) : χ = ψ ∧ τ = σ := by
  constructor
  · funext a b
    apply Units.ext
    rw [← gauge_pairing (τ := τ) u a b, e, fSymbol_grp_duality_grp_duality]
  · have t := gauge_scalar (χ := χ) (τ := τ) u 0
    rw [e] at t
    simpa only [fSymbol_duality_four_grp_grp, fSymbol_duality_grp_duality_grp, mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] using t.symm

/-- Classification with fixed labels. A supported pentagon solution with no
zero rows is gauge equivalent to exactly one standard pair `(χ, τ)`, and every
gauge transform of such a pair has these properties. -/
theorem isFusionSystem_iff_existsUnique (F : FSymbol (Label A) k) :
    IsFusionSystem F ↔
      ∃! p : (A → A → kˣ) × k, IsParameterPair p.1 p.2 ∧
        ∃ u, gaugeTransform u F = fSymbol p.1 p.2 := by
  constructor
  · intro h
    obtain ⟨χ, τ, hp, he⟩ := h.normalForm
    refine ⟨(χ, τ), ⟨hp, h.normalizingGauge, he⟩, ?_⟩
    rintro ⟨ψ, σ⟩ ⟨_, u, hu⟩
    have e : gaugeTransform (h.normalizingGauge * u⁻¹) (fSymbol ψ σ) = fSymbol χ τ := by
      change gaugeTransform u F = fSymbol ψ σ at hu
      rw [← hu, ← gaugeTransform_mul, mul_assoc, inv_mul_cancel, mul_one, he]
    exact Prod.ext (parameters_eq_of_gauge e).1 (parameters_eq_of_gauge e).2
  · rintro ⟨p, ⟨hp, u, hu⟩, _⟩
    have g := hp.fusionSystem.gauge u⁻¹
    rwa [← hu, ← gaugeTransform_mul, inv_mul_cancel, gaugeTransform_one] at g

end CatLib.TambaraYamagami
