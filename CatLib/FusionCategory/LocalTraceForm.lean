/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:38:50 +08:00
-/
module

public import CatLib.FusionCategory.FrobeniusSeparability
public import CatLib.FusionCategory.LocalModuleFusion

/-! # The normalized trace form of a connected étale algebra

If the Drinfeld trace is nonzero, the regular trace form `t : A ⟶ 𝟙`
gives a bimodule section `s : A ⟶ A ⊗ A` of multiplication.
The normalization is `η ≫ t = tr(d_A)`, and the Casimir element `η ≫ s`
contracts with `t` to the unit of `A`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj Limits
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Evaluating one leg of the Casimir element at the Frobenius form gives the unit. -/
theorem cup_counit [ExactPairing A A] (t : A ⟶ 𝟙_ C) (cap : ε_ A A = μ[A] ≫ t) :
    η_ A A ≫ A ◁ t ≫ (ρ_ A).hom = η[A] := by
  calc
    _ = η_ A A ⊗≫ A ◁ (A ◁ η[A] ≫ μ[A] ≫ t) ⊗≫ 𝟙 A := by
      rw [← Category.assoc (A ◁ η[A]), MonObj.mul_one]
      monoidal
    _ = 𝟙 (𝟙_ C) ⊗≫ (η_ A A ▷ (𝟙_ C) ≫ (A ⊗ A) ◁ η[A]) ⊗≫ A ◁ ε_ A A ⊗≫ 𝟙 A := by
      rw [cap]
      monoidal
    _ = η[A] ⊗≫ (η_ A A ▷ A ⊗≫ A ◁ ε_ A A) ⊗≫ 𝟙 A := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A right-linear coproduct splitting the unit splits multiplication on all of `A`. -/
theorem split_of_casimir (s : A ⟶ A ⊗ A) (hs : IsBimoduleComultiplication s)
    (h : η[A] ≫ s ≫ μ[A] = η[A]) : s ≫ μ[A] = 𝟙 A := by
  have lin : μ[A] ≫ s ≫ μ[A] = (s ≫ μ[A]) ▷ A ≫ μ[A] := by
    rw [← Category.assoc, hs.2, Category.assoc, Category.assoc, ← MonObj.mul_assoc,
      comp_whiskerRight, Category.assoc]
  apply (cancel_epi (λ_ A).hom).mp
  rw [← MonObj.one_mul, Category.assoc, lin, ← comp_whiskerRight_assoc, h, Category.comp_id]

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A]

/-- A normalized Frobenius form and a compatible bimodule section exist
whenever the Drinfeld trace of a connected étale algebra is nonzero. -/
theorem exists_normalized_trace (ha : IsConnectedEtaleAlgebraObject k A)
    (hn : (leftQuantumTrace (drinfeldIso A).hom).asHom ≠ 0) :
    ∃ (t : A ⟶ 𝟙_ C) (s : A ⟶ A ⊗ A), η[A] ≫ t = (leftQuantumTrace (drinfeldIso A).hom).asHom ∧
      IsBimoduleComultiplication s ∧ s ≫ μ[A] = 𝟙 A ∧
        η[A] ≫ s ≫ A ◁ t ≫ (ρ_ A).hom = η[A] := by
  let := ha.1.1
  let := RightModules.simple_regular_of_finrank_one k A (RightModules.semisimple_of_fusion k ha.1.2 _) ha.2
  obtain ⟨t,ht⟩ := FusionCenter.regular_trace_unit (drinfeldIso A).hom η[A] μ[A] (MonObj.one_mul _)
  have nt : t ≠ 0 := fun z => hn (by rw [← ht,z,comp_zero])
  have ne : η[A] ≠ 0 := fun z => hn (by rw [← ht,z,zero_comp])
  let : IsIso (toDual t) := isIso_of_simple_regular k nt
  let : ExactPairing A A := exactPairing t
  have cap : ε_ A A = μ[A] ≫ t := toDual_evaluation t
  have hs := comul_bimodule t cap
  refine ⟨t,comul A,ht,hs,split_of_casimir _ hs ?_,?_⟩
  · rw [← Category.assoc, unit_comul]
    obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' η[A] ne).mp ha.2 (η_ A A ≫ μ[A])
    have eq : z = 1 := by
      apply smul_left_injective k hn
      change z • (leftQuantumTrace (drinfeldIso A).hom).asHom =
        (1 : k) • (leftQuantumTrace (drinfeldIso A).hom).asHom
      rw [one_smul, ← ht, ← Linear.smul_comp, hz, Category.assoc, ht]
      exact casimir_trace t
    rw [← hz, eq, one_smul]
  · rw [← Category.assoc, unit_comul, cup_counit t cap]

end CatLib.FrobeniusPairing
